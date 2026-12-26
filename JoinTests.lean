import JoinProjection
import FourThirds
import GraphRepresentation
import SupportCopies
import ExpansionSimple

/-!
# A graph test on prescribed even classes

The sizes of the classes can be large while the number of classes
stays fixed. Each class requires just one parity join.
-/

namespace RailBridge.SharedJoins
open Finset Binary
noncomputable section
local notation "𝔽" => ZMod 2

open Layers FractionalCuts TSPRealTours

/-- For n classes test any prescription of m vertices in each class.
Use a simple bipartite graph of degree and minimum cut 2d. -/
def ClassTest (d n m : ℕ) : Prop :=
  ∀ (V E K : Type) [Fintype V] [Fintype E] [Fintype K] [DecidableEq K],
    3 ≤ Fintype.card V → Fintype.card K = n →
    ∀ (L : V → K), (∀ i, (univ.filter fun v => L v = i).card = m) →
    ∀ (g : E → V × V),
      Function.Injective (fun e => s((g e).1,(g e).2)) →
      (∃ z : V → Bool, ∀ e, z (g e).1 ≠ z (g e).2) →
      (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) →
      (∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) →
    ∀ (w : E → ℝ), (∀ e, 0 ≤ w e) → Within g L w (4/3 * (1/d) * ∑ e, w e)

variable {d n m : ℕ}

/-- On a simple regular bipartite graph a tour bound gives constant edge budgets. -/
theorem graph_budget (hd : 0 < d) (H : PathTest (4/3) d)
    {V E : Type} [Fintype V] [Fintype E] (hv : 3 ≤ Fintype.card V)
    {g : E → V × V} (hi : Function.Injective (fun e => s((g e).1,(g e).2)))
    (hz : ∃ z : V → Bool, ∀ e, z (g e).1 ≠ z (g e).2)
    (hreg : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) :
    Connected g univ ∧ ∃ r, TourBudget g r (fun _ => 4/3 * (1/d)) := by
  classical
  obtain ⟨z,hz⟩ := hz
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hx := graphPoint_feasible (2*d) (by omega) g hl hreg hcut
  have he : 2 / (↑(2*d : ℕ) : ℝ) = 1 / (d : ℝ) := by push_cast; field_simp
  have hu (i j) : graphPoint (2*d) g i j = 0 ∨ graphPoint (2*d) g i j = 1 / (d : ℝ) := by
    rw [← he]
    exact Join.graphPoint_simple _ g hl (fun _ _ h => hi (Sym2.eq_iff.mpr h)) _ _
  have hb (i j) (h : z i = z j) : graphPoint (2*d) g i j = 0 := by
    by_contra hne
    obtain ⟨e,he'|he'⟩ := support_copy (lt_of_le_of_ne (hx.nonneg i j) (Ne.symm hne))
    · exact hz e (by rw [he']; exact h)
    · exact hz e (by rw [he']; exact h.symm)
  have hall : Connected g univ := by
    intro f hf i j
    by_contra h
    have ht := hcut f ⟨i,j,h⟩
    have he' : boundary g f = 0 := sum_eq_zero fun e h' => by simp [jump,hf e h']
    omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r := Classical.arbitrary V
  have ht : TourBudget g r (fun _ => 4/3 * (1/d)) := by
    intro c cs cd cn ct
    rw [← mul_sum, mul_assoc,← he,← graphPoint_cost _ _ _ cs]
    exact (uniform_iff_paths (by norm_num : (0 : ℝ) ≤ 4/3) hd).mpr H V hv r _ hx hu z hb
      c cs cd cn ct
  exact ⟨hall,r,ht⟩

/-- A tour bound supplies all even multiplicities, including a single pair per class. -/
theorem classes_of_paths (hd : 0 < d) (H : PathTest (4/3) d) (n : ℕ) (hm : Even m) :
    ClassTest d n m := by
  classical
  intro V E K _ _ _ _ hv _ L hL g hi hz hreg hcut w hw
  obtain ⟨hall,r,ht⟩ := graph_budget hd H hv hi hz hreg hcut
  rw [mul_sum]
  exact within_of_tour r hall (b := fun _ => 4/3 * (1/d)) (fun _ => by positivity) ht
    (fun i => (hL i).symm ▸ hm) w hw

private theorem uniform_simple {V E : Type} [DecidableEq V] [Fintype E]
    (hd : 0 < d) {g : E → V × V} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : ∀ i j, graphPoint (2*d) g i j = 0 ∨ graphPoint (2*d) g i j = 1 / (d : ℝ)) :
    Function.Injective (fun e => s((g e).1,(g e).2)) := by
  classical
  intro e f he
  by_contra hn
  have h : edgeInd (g f).1 (g f).2 (g e).1 (g e).2 = 1 := by
    rcases Sym2.eq_iff.mp he with ⟨h,k⟩|⟨h,k⟩ <;> simp [edgeInd,h,k,hl f]
  have ht := add_le_sum (s := univ)
    (f := fun a => edgeInd (g a).1 (g a).2 (g e).1 (g e).2)
    (fun a _ => edgeInd_nonneg _ _ _ _) (mem_univ e) (mem_univ f) hn
  dsimp only at ht
  rw [h, show edgeInd (g e).1 (g e).2 (g e).1 (g e).2 = 1 by simp [edgeInd, hl e]] at ht
  have hh := hu (g e).1 (g e).2
  unfold graphPoint at hh
  push_cast at hh
  rcases hh with hh|hh <;> field_simp at hh
  simp only [hd.ne',or_false] at hh
  linarith

#print axioms classes_of_paths

/-- Only one positive even size for each number of classes is necessary. -/
def JoinTest (d : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ m, 2 ≤ m ∧ Even m ∧ ClassTest d n m

/-- A cyclic lift gives a simple graph. The sum of its projected edge prices
is the order of the lift times the denominator times the initial objective. -/
theorem graph_of_layers (hd : 0 < d) (hm : 2 ≤ m)
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hu : ∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ))
    {z : V → Bool} (hz : ∀ i j, z i = z j → x i j = 0)
    {c : V → V → ℝ} (cs : ∀ i j, c i j = c j i) (cd : ∀ i, c i i = 0) :
    ∃ (E : Type) (_ : Fintype E) (g : E → (Fin m × V) × (Fin m × V)),
      Function.Injective (fun e => s((g e).1,(g e).2)) ∧
      (∃ z : Fin m × V → Bool, ∀ e, z (g e).1 ≠ z (g e).2) ∧
      (∀ q : Fin m × V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) ∧
      (∀ f : Fin m × V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) ∧
      1 / (d : ℝ) * (∑ e, price r c (g e).1 (g e).2) =
        (Fintype.card (Fin m) : ℝ) * objective c x := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2*d) := ⟨by omega⟩
  obtain ⟨S,_,_,hS⟩ := half_neighbors hx r hd hu
  let y := point (finRotate m) r S x
  have hy : SubtourFeasible y := point_feasible hx hS (fin_rotate_constant hm)
  have hyu (i j) : y i j = 0 ∨ y i j = 1 / (d : ℝ) := by
    unfold y point
    split
    · exact hu i.2 j.2
    exact Or.inl rfl
  have hscale (i j) : ∃ b : ℕ, (↑(2*d : ℕ) : ℝ) * y i j = 2 * (b : ℝ) := by
    rcases hyu i j with h|h
    · exact ⟨0,by simp [h]⟩
    refine ⟨1,?_⟩
    rw [h]
    push_cast
    field_simp
  obtain ⟨E,_,g,hl,hr,hcut,he⟩ := graph_representation hy (2*d) (by omega) hscale
  have hi := uniform_simple hd hl (by rwa [← he])
  have hb (e) : z (g e).1.2 ≠ z (g e).2.2 := by
    intro h
    have hp := positive_copy (k := 2*d) hl e
    rw [← he] at hp
    simp [y,point,hz _ _ h] at hp
  refine ⟨E,inferInstance,g,hi,⟨fun i => z i.2,hb⟩,hr,hcut,?_⟩
  let C : Fin m × V → Fin m × V → ℝ := price r c
  have hs (i j) : C i j = C j i := sum_congr rfl fun _ _ => cs _ _
  have hprice : objective C y = (Fintype.card (Fin m) : ℝ) * objective c x :=
    price_value _ _ _ _ cd
  rw [he,graphPoint_cost _ _ C hs] at hprice
  rw [show 2 / (↑(2*d : ℕ) : ℝ) = 1 / (d : ℝ) by push_cast; field_simp] at hprice
  exact hprice

#print axioms graph_budget
#print axioms graph_of_layers

theorem paths_of_classes (hd : 0 < d) (H : JoinTest d) : PathTest (4/3) d := by
  apply (uniform_iff_paths (by norm_num) hd).mp
  intro V _ _ hn r x hx hu z hz c cs cd cn ct
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨m,hm,_,ht⟩ := H _ hn
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨E,_,g,hi,hb,hr,hcut,hprice⟩ := graph_of_layers hd hm r hx hu hz cs cd
  have hsize : 3 ≤ Fintype.card (Fin m × V) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hL (v : V) : (univ.filter (fun p : Fin m × V => p.2 = v)).card = m := by
    rw [card_filter,Fintype.sum_prod_type]
    simp
  let C : Fin m × V → Fin m × V → ℝ := price r c
  have hw := ht _ _ V hsize rfl Prod.snd hL g hi hb hr hcut
    (fun e => C (g e).1 (g e).2) (fun _ => sum_nonneg fun _ _ => cn _ _)
  apply Within.project (g := g) r c cs cd ct
  rwa [mul_left_comm,← hprice,← mul_assoc]

theorem paths_iff_classes (hd : 0 < d) : PathTest (4/3) d ↔ JoinTest d :=
  ⟨fun h n _ => ⟨2,le_rfl,by decide,classes_of_paths hd h n (by decide)⟩,
    paths_of_classes hd⟩

#print axioms paths_of_classes
#print axioms paths_iff_classes

end
end RailBridge.SharedJoins

namespace SymmetricLimits
open RailBridge.SharedJoins

theorem half_integral_iff_class_joins : HalfIntegralBound ↔ JoinTest 2 :=
  half_integral_iff_paths.trans (paths_iff_classes (by decide))

theorem four_thirds_iff_class_joins (b : ℕ) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → JoinTest d := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun _ => forall_congr' fun _ => paths_iff_classes (by omega)

#print axioms half_integral_iff_class_joins
#print axioms four_thirds_iff_class_joins

end SymmetricLimits
