import TripleLines.Rows
import QuarticWalkCost

/-!
# A path substitution that preserves the reserve
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

section

variable {V W E F I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I]
    {g : E ⊕ I → V × V} {p : Fin 3 → E ⊕ I → Bool}
    {h : F → W × W} {a : I → W × W} {r : Fin 3 → F → Bool} {s : Fin 3 → I → Bool}

def side {A : Type} (x : A × A) (b : Bool) := if b then x.2 else x.1

/-- Insert the graph h along the edges of type I. Each old end receives
one link to the corresponding pin. The other edges keep their endpoints. -/
def extend (g : E ⊕ I → V × V) (h : F → W × W) (a : I → W × W) :
    E ⊕ I × Bool ⊕ F → (V ⊕ W) × (V ⊕ W)
  | .inl e => (.inl (g (.inl e)).1,.inl (g (.inl e)).2)
  | .inr (.inl (i,b)) => (.inl (side (g (.inr i)) b),.inr (side (a i) b))
  | .inr (.inr e) => (.inr (h e).1,.inr (h e).2)

def extendRows (p : Fin 3 → E ⊕ I → Bool) (r : Fin 3 → F → Bool) :
    Fin 3 → E ⊕ I × Bool ⊕ F → Bool
  | j,.inl e => p j (.inl e)
  | j,.inr (.inl (i,_)) => p j (.inr i)
  | j,.inr (.inr e) => r j e

def ports (p : Fin 3 → E ⊕ I → Bool) (j : Fin 3) (i : I) := p j (.inr i)

def changes {Y : Type} [DecidableEq Y] (h : F → W × W) (f : W → Y) : Finset F :=
  univ.filter fun e => f (h e).1 ≠ f (h e).2

/-- In each row, paths join the designated pairs and visit the new cities.
The last inequality charges every separated pair to a different internal edge. -/
structure Passage (h : F → W × W) (a : I → W × W)
    (s : Fin 3 → I → Bool) (r : Fin 3 → F → Bool) : Prop where
  degrees : ∀ j b (f : W → ℕ),
    (∑ e ∈ color (r j) b, (f (h e).1 + f (h e).2)) +
    (∑ i ∈ color (s j) b, (f (a i).1 + f (a i).2)) = 2 * ∑ w, f w
  paths : ∀ {Y : Type} (j) (b) (f : W → Y), (∀ e ∈ color (r j) b, f (h e).1 = f (h e).2) →
    (∀ i ∈ color (s j) b, f (a i).1 = f (a i).2) ∧
    (∀ w, ∃ i ∈ color (s j) b, f w = f (a i).1)
  cost : ∀ {Y : Type} [DecidableEq Y] (f : W → Y), (changes a f).card ≤ (changes h f).card

theorem Passage.parity (hs : Passage h a s r) (j : Fin 3) (b : Bool) (f : W → ZMod 2) :
    (∑ e ∈ color (r j) b, (f (h e).1 + f (h e).2)) +
    (∑ i ∈ color (s j) b, (f (a i).1 + f (a i).2)) = 0 := by
  have hc := congrArg (Nat.cast (R := ZMod 2)) (hs.degrees j b (fun x => (f x).val))
  simpa [ZMod.natCast_zmod_val,show (2 : ZMod 2) = 0 by decide] using hc

omit [Fintype V] [Fintype W] in
theorem expand_sum {A : Type} [AddCommMonoid A] (g : E ⊕ I → V × V) (h : F → W × W)
    (a : I → W × W) (p : Fin 3 → E ⊕ I → Bool) (r : Fin 3 → F → Bool)
    (j : Fin 3) (b : Bool) (f : V ⊕ W → A) :
    (∑ e ∈ color (extendRows p r j) b,
      (f (extend g h a e).1 + f (extend g h a e).2)) =
    (∑ e ∈ color (p j) b, (f (.inl (g e).1) + f (.inl (g e).2))) +
    ((∑ e ∈ color (r j) b, (f (.inr (h e).1) + f (.inr (h e).2))) +
    ∑ i ∈ color (ports p j) b, (f (.inr (a i).1) + f (.inr (a i).2))) := by
  simp only [color,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,extend,extendRows,side,ports,Bool.false_eq_true,↓reduceIte]
  rw [add_assoc]
  congr 1
  rw [add_comm (∑ e : F, if r j e = b then
    f (.inr (h e).1) + f (.inr (h e).2) else 0),← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p j (.inr i) = b <;> simp [hi,add_assoc,add_comm,add_left_comm]

#print axioms Passage.parity

theorem Passage.even (hs : Passage h a (ports p) r) (ht : SixRows g p) (j : Fin 3) (b : Bool) :
    EvenState (extend g h a) (color (extendRows p r j) b) := by
  intro f
  rw [expand_sum]
  exact (congrArg₂ (· + ·) (ht.even j b (f ∘ Sum.inl))
    (hs.parity j b (f ∘ Sum.inr))).trans (zero_add _)

#print axioms Passage.even

end

/-! ## Restrict the labels of all six rows to the initial cities -/

section

variable {V W E F I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I]
    {g : E ⊕ I → V × V} {p : Fin 3 → E ⊕ I → Bool}
    {h : F → W × W} {a : I → W × W} {r : Fin 3 → F → Bool} {s : Fin 3 → I → Bool}
variable {Y : Type} [DecidableEq Y]

private theorem step_bound (x y u v : Y) :
    (if x ≠ y then 1 else 0 : ℕ) ≤ (if y ≠ v then 1 else 0) +
      (if x ≠ u then 1 else 0) + (if u ≠ v then 1 else 0) := by
  by_cases hu : x = u
  · subst u
    by_cases hv : y = v
    · subst v
      simp
    simp [hv]
    split <;> omega
  simp [hu]
  split <;> omega

omit [Fintype V] in
theorem Passage.changes (hs : Passage h a s r) (g : E ⊕ I → V × V) (f : V ⊕ W → Y) :
    (PairRank.changes g (f ∘ Sum.inl)).card ≤ (PairRank.changes (extend g h a) f).card := by
  have hc := hs.cost (f ∘ Sum.inr)
  simp only [PairRank.changes,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Function.comp_apply,extend,side,Bool.false_eq_true,↓reduceIte] at hc ⊢
  apply Nat.add_le_add_left
  refine le_trans ?_ (Nat.add_le_add_left hc _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => step_bound _ _ _ _

theorem Passage.labels (hs : Passage h a (ports p) r)
    {i : Fin 3 × Bool} (f : V ⊕ W → Y)
    (hf : ∀ e ∈ color (extendRows p r i.1) i.2,
      f (extend g h a e).1 = f (extend g h a e).2) :
    (∀ e ∈ color (p i.1) i.2, f (.inl (g e).1) = f (.inl (g e).2)) ∧
    deficit (f ∘ Sum.inl) = deficit f := by
  have hl (j : I) (b : Bool) (hj : j ∈ color (ports p i.1) i.2) :
      f (.inl (side (g (.inr j)) b)) = f (.inr (side (a j) b)) :=
    hf (.inr (.inl (j,b))) (by simpa [color,extendRows,ports] using hj)
  obtain ⟨hpair,hcover⟩ := hs.paths i.1 i.2 (f ∘ Sum.inr)
    (fun e he => hf (.inr (.inr e)) (by simpa [color,extendRows] using he))
  constructor
  · rintro (e|j) he
    · exact hf (.inl e) (by simpa [color,extendRows] using he)
    have hj : j ∈ color (ports p i.1) i.2 := by simpa [color,ports] using he
    exact (hl j false hj).trans ((hpair j hj).trans (hl j true hj).symm)
  have him : univ.image (f ∘ Sum.inl) = univ.image f := by
    ext y
    simp only [mem_image,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨.inl v,rfl⟩
    rintro ⟨v|w,rfl⟩
    · exact ⟨v,rfl⟩
    obtain ⟨j,hj,he⟩ := hcover w
    exact ⟨_,(hl j false hj).trans he.symm⟩
  rw [deficit,deficit,him]

/-- Use one label tuple for all rows. This step bounds the common set
of paid edges. Independent bounds for each of the six rows would not suffice. -/
theorem SixRows.extend (ht : SixRows g p) (hs : Passage h a (ports p) r) :
    SixRows (PairRank.extend g h a) (extendRows p r) := by
  classical
  refine ⟨hs.even ht,?_⟩
  intro Z _ P f hf
  let F x i := f i x
  let Q := PairRank.changes g (F ∘ Sum.inl)
  have hi : PairRank.changes (PairRank.extend g h a) F ⊆ P := by
    intro e he
    by_contra hn
    exact (mem_filter.mp he).2 (funext fun i => hf i e (Or.inr hn))
  have hc : Q.card ≤ P.card := le_trans (hs.changes g F) (card_le_card hi)
  have hl (i) := hs.labels (i := i) (f i) (fun e he => hf i e (Or.inl he))
  have hb := ht.budget Q (fun i => f i ∘ Sum.inl) (by
    intro i e he
    rcases he with h'|h'
    · exact (hl i).1 e h'
    have hxy : F (.inl (g e).1) = F (.inl (g e).2) := by
      simpa [Q,PairRank.changes] using h'
    exact congrFun hxy i)
  have hd (i) := (hl i).2
  simp_rw [hd] at hb
  exact hb.imp_right (fun h' => h'.trans hc)

#print axioms SixRows.extend

end

/-! ## A quartic graph after each insertion -/

section

variable {V W E F I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I]
    {g : E ⊕ I → V × V} {p : Fin 3 → E ⊕ I → Bool}
    {h : F → W × W} {a : I → W × W} {r : Fin 3 → F → Bool} {s : Fin 3 → I → Bool}

omit [Fintype V] [Fintype W] in
private theorem combine_rows (p : E → Bool) (f : E → ℕ) :
    (∑ e ∈ color p true, f e) + (∑ e ∈ color p false, f e) = ∑ e, f e := by
  rw [color,color,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by cases he : p e <;> simp

theorem Passage.regular (hs : Passage h a (ports p) r)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x) (f : V ⊕ W → ℕ) :
    (∑ e, (f (extend g h a e).1 + f (extend g h a e).2)) = 4 * ∑ x, f x := by
  have he (b) := expand_sum g h a p r 0 b f
  have hz (b) := hs.degrees 0 b (f ∘ Sum.inr)
  simp only [Function.comp_apply] at hz
  have hx := hr (f ∘ Sum.inl)
  simp only [Function.comp_apply] at hx
  rw [← combine_rows (extendRows p r 0),he,he,hz,hz,
    add_add_add_comm,combine_rows,hx,Fintype.sum_sum_type]
  omega

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I] in
theorem extend_loopless (hg : ∀ e, (g e).1 ≠ (g e).2) (hh : ∀ e, (h e).1 ≠ (h e).2)
    (a : I → W × W) : ∀ e, (extend g h a e).1 ≠ (extend g h a e).2 := by
  rintro (e|⟨i,b⟩|f) <;> simp [extend,hg,hh]

open FractionalCuts

theorem SixRows.feasible {U A : Type} [Fintype U] [DecidableEq U] [Fintype A]
    {d : A → U × U} {x : Fin 3 → A → Bool} (hs : SixRows d x)
    (hl : ∀ e, (d e).1 ≠ (d e).2) (hr : ∀ q : U → ℕ,
      (∑ e, (q (d e).1 + q (d e).2)) = 4 * ∑ v, q v) :
    SubtourFeasible (graphPoint 4 d) := graphPoint_feasible _ (by decide) d hl hr hs.cuts

#print axioms Passage.regular
#print axioms SixRows.feasible

end

end
end RailBridge.PairRank
