import ShoreJoins
import PairCore
import MarkedSplice
import ParityCharacter
import QuarticWalkCost

/-!
# Replace a contracted vertex by a connected join

The exterior walk fixes the required parities inside the shore.
The interior law realizes those parities with the same edge budget for every exterior walk.
-/

namespace RailBridge.Paired
open Finset TSPRealTours
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V}

/-- Keep the endpoints of exterior edges. Replace interior edges by loops of price zero. -/
private theorem exterior_walk (s : S) (hg : Quartic (sideGraph g Sᶜ))
    (ht : TourBudget (sideGraph g Sᶜ) none (fun _ => 2/3))
    (c : V → V → ℝ) (cz : ∀ i, c i i = 0) (cn : ∀ i j, 0 ≤ c i j) :
    ∃ (B : Type) (_ : Fintype B) (b : B → V × V),
      (∀ f : V → 𝔽, (∀ u v : S, f u.val = f v.val) →
        ∑ e, (f (b e).1 + f (b e).2) = 0) ∧
      (∀ f : V → Bool, (∀ u v : S, f u.val = f v.val) →
        (∀ e, f (b e).1 = f (b e).2) → ∀ u v, f u = f v) ∧
      (∑ e, c (b e).1 (b e).2) ≤ 2/3 * ∑ e,
        if (g e).1 ∈ S ∧ (g e).2 ∈ S then 0 else c (g e).1 (g e).2 := by
  let d (e : E) := if (g e).1 ∈ S ∧ (g e).2 ∈ S then (s.val,s.val) else g e
  let w (e : E) := c (d e).1 (d e).2
  have hall : Connected (sideGraph g Sᶜ) univ := by
    intro f hf u v
    by_contra hv
    have hc := hg.cuts f ⟨u,v,hv⟩
    have hz : boundary (sideGraph g Sᶜ) f = 0 :=
      sum_eq_zero fun e _ => by simp [jump,hf e (mem_univ e)]
    omega
  obtain ⟨R,F,he,hj,hc⟩ := priced_parity none hall (by intro; norm_num) ht w (fun _ => cn _ _)
  let b : ↥R ⊕ (↥F ⊕ ↥F) → V × V :=
    Sum.elim (fun e => d e.val) (Sum.elim (fun e => d e.val) (fun e => d e.val))
  have lift {α : Type} (f : V → α) (hf : ∀ u v : S, f u.val = f v.val) :
      ∃ h : Option ↥(Sᶜ) → α, (∀ i, h (sideVertex Sᶜ i) = f i) ∧
        ∀ e, h (sideGraph g Sᶜ e).1 = f (d e).1 ∧ h (sideGraph g Sᶜ e).2 = f (d e).2 := by
    let h := Option.elim' (f s.val) (fun v : ↥(Sᶜ) => f v.val)
    have hx (i : V) : h (sideVertex Sᶜ i) = f i := by
      by_cases hi : i ∈ S
      · rw [side_none _ (by simpa using hi)]
        exact hf s ⟨i,hi⟩
      exact (congrArg h (side_some _ (⟨i,mem_compl.mpr hi⟩ : ↥(Sᶜ))))
    refine ⟨h,hx,fun e => ?_⟩
    simp only [sideGraph,hx,d]
    split
    · next hi => exact ⟨hf ⟨_,hi.1⟩ s,hf ⟨_,hi.2⟩ s⟩
    exact ⟨rfl,rfl⟩
  refine ⟨_,inferInstance,b,?_,?_,?_⟩
  · intro f hf
    obtain ⟨h,_,hs⟩ := lift f hf
    let a (e) := f (d e).1 + f (d e).2
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ i : ↥R, a i.val) + ((∑ i : ↥F, a i.val) + ∑ i : ↥F, a i.val) = 0
    rw [show ∀ t : 𝔽, t+t=0 by decide,add_zero,sum_coe_sort R a,← he h]
    exact sum_congr rfl fun e _ => by rw [(hs e).1,(hs e).2]
  · intro f hf hb u v
    obtain ⟨h,hx,hs⟩ := lift f hf
    rw [← hx u,← hx v]
    apply hj
    intro e hmem
    rw [(hs e).1,(hs e).2]
    rcases mem_union.mp hmem with h|h
    · exact hb (Sum.inl ⟨e,h⟩)
    exact hb (Sum.inr (Sum.inl ⟨e,h⟩))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i : ↥R, w i.val) + ((∑ i : ↥F, w i.val) + ∑ i : ↥F, w i.val) ≤ _
  rw [sum_coe_sort R w,sum_coe_sort F w,← two_mul]
  refine hc.trans_eq ?_
  rw [← mul_sum]
  congr 1
  exact sum_congr rfl fun e _ => by simp only [w,d]; split <;> simp [cz]


variable [Nontrivial V]

/-- An exterior walk can visit the contracted vertex any number of times.
A single distribution of tours pays for the exterior walk and two thirds of each interior edge. -/
theorem expand_walk {B : Type} [Fintype B] (s : S) (r : V)
    (g : E → Option ↥S × Option ↥S) (hsize : 4 ≤ S.card) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    (b : B → V × V)
    (he : ∀ f : V → 𝔽, (∀ u v : S, f u.val = f v.val) →
      ∑ e, (f (b e).1 + f (b e).2) = 0)
    (hj : ∀ f : V → Bool, (∀ u v : S, f u.val = f v.val) →
      (∀ e, f (b e).1 = f (b e).2) → ∀ u v, f u = f v) :
    let π := Option.elim' s.val (fun i : S => i.val)
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (l : I → List V),
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        (∑ i, p i * pathCost c r (l i) r) ≤ (∑ e, c (b e).1 (b e).2) +
          2/3 * ∑ e ∈ univ \ star g none, c (π (g e).1) (π (g e).2) := by
  classical
  intro π
  let ext (f : ↥S → 𝔽) (u : V) := Option.elim' 0 f (sideVertex S u)
  have hrest (f : ↥S → 𝔽) (u : S) : ext f u.val = f u := by
    unfold ext
    rw [side_some]
    rfl
  let L (f : ↥S → 𝔽) := ∑ e, (ext f (b e).1 + ext f (b e).2)
  have ha (f h : ↥S → 𝔽) : L (f+h) = L f + L h := by
    have hext (v : V) : ext (f+h) v = ext f v + ext h v := by
      unfold ext
      cases sideVertex S v <;> simp [Option.elim']
    unfold L
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hext]; abel
  have hc : L (fun _ => 1) = 0 := he _ fun u v => by rw [hrest,hrest]
  obtain ⟨I,_,p,K,_,a,hp,hm,_,hpar,hcon,hcost⟩ :=
    connected_join_law (by simpa using hsize) hg hl hr L ha hc
  let d (i : I) : B ⊕ K i → V × V :=
    Sum.elim b (fun j => (π (a i j).1,π (a i j).2))
  have heven (i : I) (f : V → 𝔽) : ∑ e, (f (d i e).1 + f (d i e).2) = 0 := by
    let h := f ∘ π ∘ some
    have hz := he (f + ext h) (fun u v => by
      simp only [Pi.add_apply,hrest]
      change f u.val + f u.val = f v.val + f v.val
      rw [show ∀ t : 𝔽, t+t=0 by decide,show ∀ t : 𝔽, t+t=0 by decide])
    rw [Fintype.sum_sum_type]
    change (∑ e, (f (b e).1 + f (b e).2)) +
      ∑ j, ((f ∘ π) (a i j).1 + (f ∘ π) (a i j).2) = 0
    rw [hpar,show L ((f ∘ π) ∘ some) = L h from rfl]
    unfold L
    rw [← sum_add_distrib,← hz]
    exact sum_congr rfl fun e _ => add_add_add_comm _ _ _ _
  have hconn (i : I) (f : V → Bool) (hf : ∀ e, f (d i e).1 = f (d i e).2) :
      ∀ u v, f u = f v := by
    apply hj f _ (fun e => hf (.inl e))
    exact hcon i (f ∘ π) (fun j => hf (.inr j))
  choose l ht hb using fun i => parity_tour r (d i) (heven i) (hconn i)
  refine ⟨I,_,p,l,hp,hm,ht,?_⟩
  intro c cs cz ct
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i c cs cz ct) (hp i).le).trans_eq ?_
  simp_rw [Fintype.sum_sum_type,mul_add]
  simp only [d,Sum.elim_inl,Sum.elim_inr]
  rw [sum_add_distrib,← sum_mul,hm,one_mul]
  exact congrArg (_ + ·) (hcost (fun u v => c (π u) (π v)) (fun _ _ => cs _ _) (fun _ => cz _))

#print axioms expand_walk


/-- Contract the exterior. Remove loops and count the cycle pairs. -/
def shoreCount (g : E → V × V) (S : Finset V) : ℕ :=
  let a := sideGraph g S
  intersectionCount (fun e : {e // (a e).1 ≠ (a e).2} => a e.val)

omit [Fintype V] [Nontrivial V] in
private theorem interior_price (s : S) (g : E → V × V) (c : V → V → ℝ) (cz : ∀ i, c i i = 0) :
    let a := sideGraph g S
    let d := fun e : {e // (a e).1 ≠ (a e).2} => a e.val
    let π := Option.elim' s.val (fun i : S => i.val)
    (∑ e ∈ univ \ star d none, c (π (d e).1) (π (d e).2)) =
      ∑ e, if (g e).1 ∈ S ∧ (g e).2 ∈ S then c (g e).1 (g e).2 else 0 := by
  intro a d π
  let w (e : E) := if e ∈ star a none then 0 else c (π (a e).1) (π (a e).2)
  have hzero (e : E) (he : ¬ (a e).1 ≠ (a e).2) : w e = 0 := by
    simp [w,not_ne_iff.mp he,cz]
  have h := Fintype.sum_subtype_add_sum_subtype (fun e => (a e).1 ≠ (a e).2) w
  have hz : (∑ e : {e // ¬ (a e).1 ≠ (a e).2}, w e.val) = 0 :=
    sum_eq_zero (fun e _ => hzero e.val e.property)
  rw [hz,add_zero] at h
  have hj : univ \ star d none = univ.filter (fun e => e.val ∉ star a none) := by
    ext i
    simp [d,star]
  rw [hj,sum_filter]
  have heq (e : {e // (a e).1 ≠ (a e).2}) :
      (if e.val ∉ star a none then c (π (d e).1) (π (d e).2) else 0) = w e.val := by
    simp only [w,d,ite_not]
  simp_rw [heq]
  rw [h]
  refine sum_congr rfl fun e _ => ?_
  by_cases hu : (g e).1 ∈ S <;> by_cases hv : (g e).2 ∈ S <;>
    simp [w,a,π,star,sideGraph,sideVertex,hu,hv,Option.elim',cz]


/-- A four-edge shore with residue two preserves the tour budget of the contraction.
No condition on boundary pairings or on the number of root visits is necessary. -/
theorem intersection_expand (r : V) (hg : Quartic g)
    (hsize : 4 ≤ S.card) (ho : S ≠ univ) (hcut : (star (sideGraph g S) none).card = 4)
    (hr : shoreCount g S % 4 = 2)
    (ht : TourBudget (sideGraph g Sᶜ) none (fun _ => 2/3)) :
    TourBudget g r (fun _ => 2/3) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  let s : S := ⟨v,hv⟩
  have hcomp : Sᶜ ≠ univ := by simp [ne_empty_of_mem hv]
  have hq := side_quartic hg hcomp ((congrArg card (other_root g S)).trans hcut)
  have hi := trim_quartic (side_quartic hg ho hcut)
  intro c cs cz cn ct
  obtain ⟨B,_,b,he,hj,hc⟩ := exterior_walk s hq ht c cz cn
  obtain ⟨I,_,p,l,hp,hm,hl,hw⟩ := expand_walk s r _ hsize hi (fun e => e.property) hr b he hj
  obtain ⟨i,hb⟩ := AverageRepair.exists_le_weighted_average
    (f := fun i => pathCost c r (l i) r) (fun i => (hp i).le) hm
  refine ⟨l i,hl i,hb.trans ((hw c cs cz ct).trans ((add_le_add_right hc _).trans_eq ?_))⟩
  rw [interior_price s g c cz,← mul_add,← sum_add_distrib,← mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by split <;> simp

#print axioms intersection_expand


open FractionalCuts

/-- A counterexample with a tight shore of residue two gives one on fewer cities.
The smaller point is the contraction. The metric can change. -/
theorem smaller_violation (r : V) (hg : Quartic g)
    (hsize : 4 ≤ S.card) (ho : S ≠ univ) (htight : cutWeight (graphPoint 4 g) S = 2)
    (hr : shoreCount g S % 4 = 2)
    (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (cn : ∀ i j, 0 ≤ c i j) (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ l, IsTour r l → 4/3 * objective c (graphPoint 4 g) < pathCost c r l r) :
    let a := sideGraph g Sᶜ
    let d := fun e : {e // (a e).1 ≠ (a e).2} => a e.val
    let y := graphPoint 4 d
    Fintype.card (Option ↥(Sᶜ)) < Fintype.card V ∧
      SubtourFeasible y ∧ (∀ i j, ∃ m : ℕ, 2 * y i j = (m : ℝ)) ∧
      ∃ w, (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j) ∧
        (∀ i j k, w i k ≤ w i j + w j k) ∧
        ∀ l, IsTour none l → 4/3 * objective w y < pathCost w none l none := by
  intro a d y
  have hcut : (star (sideGraph g S) none).card = 4 := by
    rw [graphPoint_cut,← root_size] at htight
    norm_num at htight
    exact_mod_cast (show ((star (sideGraph g S) none).card : ℝ) = 4 by linarith)
  have hcomp : Sᶜ ≠ univ := by simp [card_pos.mp (show 0 < S.card by omega) |>.ne_empty]
  have hq : Quartic a := side_quartic hg hcomp ((congrArg card (other_root g S)).trans hcut)
  refine ⟨?_,(trim_quartic hq).feasible (fun e => e.property),?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_coe]
    have := card_compl_add_card S
    omega
  · intro i j
    refine ⟨∑ e, ((if i = (d e).1 ∧ j = (d e).2 then 1 else 0) +
      (if i = (d e).2 ∧ j = (d e).1 then 1 else 0)), ?_⟩
    simp only [y,graphPoint,edgeInd,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
    ring
  have hn : ¬ TourBudget a none (fun _ => 2/3) := by
    intro ht
    obtain ⟨l,hl,hc⟩ := intersection_expand r hg hsize ho hcut hr ht c cs cz cn ct
    have h := hgap l hl
    rw [graphPoint_cost _ _ _ cs] at h
    rw [← mul_sum] at hc
    norm_num at h
    linarith
  unfold TourBudget at hn
  push_neg at hn
  obtain ⟨w,hs,hz,hp,ht,hw⟩ := hn
  refine ⟨w,hs,hz,hp,ht,fun l hl => ?_⟩
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun e => (a e).1 ≠ (a e).2)
    (fun e => w (a e).1 (a e).2)
  have hzero : (∑ e : {e // ¬ (a e).1 ≠ (a e).2}, w (a e.val).1 (a e.val).2) = 0 :=
    sum_eq_zero fun e _ => by rw [not_ne_iff.mp e.property,hz]
  rw [hzero,add_zero] at hsum
  have h := hw l hl
  rw [← mul_sum,← hsum] at h
  rw [graphPoint_cost _ _ _ hs]
  exact lt_of_eq_of_lt (by norm_num; ring) h

#print axioms smaller_violation

end
end RailBridge.Paired
