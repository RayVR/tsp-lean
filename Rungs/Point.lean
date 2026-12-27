import Rungs.Total
import RegularGraphPoint

/-!
# The half-integral subtour point on the doubled core
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

open FractionalCuts

omit [DecidableEq E] in
theorem Core.order (hg : Core g) (v : V) : 4 ≤ Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hn' : Fintype.card V ≠ 2 := by
    intro h
    have h' := hg.pair univ (by simpa using h)
    simp [boundary,jump] at h'
  obtain ⟨m,hm⟩ := hg.even
  omega

omit [DecidableEq E] in
theorem loopless (hg : Core g) (t : E → 𝔽) :
    ∀ e, (graph g t e).1 ≠ (graph g t e).2 := by
  rintro (x|⟨e,i⟩) <;> simp [graph,rung,rail,hg.loopless]

omit [DecidableEq E] in
theorem regular (hg : Core g) (t : E → 𝔽) (f : City V → ℕ) :
    (∑ e, (f (graph g t e).1 + f (graph g t e).2)) = 4 * ∑ x, f x := by
  let q (x : V) := f (x,0) + f (x,1)
  have h (e : E) :
      (∑ i : 𝔽, (f ((g e).1,i) + f ((g e).2,i+t e))) = q (g e).1 + q (g e).2 := by
    have ht := both (t e) (fun i => f ((g e).2,i))
    rw [layers,zero_add]
    unfold q
    rw [← ht]
    omega
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [graph,rung,rail,h]
  simp only [layers]
  change (∑ x, q x) + (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x
  rw [hg.regular]
  omega

def splitSet (f : City V → Bool) : Finset V := univ.filter fun x => f (x,0) ≠ f (x,1)

theorem layer_jump (i : 𝔽) (x y : 𝔽 → Bool) :
    jump (decide (x 0 ≠ x 1)) (decide (y 0 ≠ y 1)) ≤
      jump (x 0) (y (0+i)) + jump (x 1) (y (1+i)) := by
  rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) i with rfl|rfl <;>
    simp only [zero_add,add_zero,twice] <;>
    generalize x 0 = a <;> generalize x 1 = b <;>
    generalize y 0 = c <;> generalize y 1 = d <;>
    revert a b c d <;> decide

omit [DecidableEq E] in
theorem split_bound (g : E → V × V) (t : E → 𝔽) (f : City V → Bool) :
    (splitSet f).card + boundary g (fun x => decide (x ∈ splitSet f)) ≤
      boundary (graph g t) f := by
  unfold boundary
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply Nat.add_le_add
  · rw [splitSet,card_filter]
    apply sum_le_sum
    intro x _
    simp [graph,rung,jump]
  refine sum_le_sum fun e _ => ?_
  simpa [splitSet,graph,rail,layers] using
    layer_jump (t e) (fun i => f ((g e).1,i)) (fun i => f ((g e).2,i))

omit [DecidableEq E] in
theorem four_cut (hg : Core g) (t : E → 𝔽) (f : City V → Bool)
    (hn : PathSubtour.Nonconstant f) : 4 ≤ boundary (graph g t) f := by
  have hb := split_bound g t f
  rcases (splitSet f).eq_empty_or_nonempty with h|⟨x,hx⟩
  · have he (v : V) : Level f v := level_of_eq (by
      by_contra hh
      have : v ∈ splitSet f := mem_filter.mpr ⟨mem_univ _,hh⟩
      simp [h] at this)
    have ht : PathSubtour.Nonconstant (fun x => f (x,0)) := by
      obtain ⟨⟨u,i⟩,⟨v,j⟩,huv⟩ := hn
      exact ⟨u,v,by simpa [he u i,he v j] using huv⟩
    have hle := Nat.mul_le_mul_left 2 (hg.cuts _ ht)
    unfold boundary at *
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    refine hle.trans (le_add_of_nonneg_of_le (Nat.zero_le _) ?_)
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    simp [graph,rail,layers,he _ _,two_mul]
  by_cases hu : splitSet f = univ
  · rw [hu,card_univ] at hb
    exact le_trans (hg.order x) (le_trans (Nat.le_add_right _ _) hb)
  obtain ⟨y,hy⟩ : ∃ y, y ∉ splitSet f := by
    by_contra! h'
    exact hu (eq_univ_of_forall h')
  have hmin := hg.cuts (fun x => decide (x ∈ splitSet f)) ⟨x,y,by simp [hx,hy]⟩
  have hx' := card_pos.mpr (show (splitSet f).Nonempty from ⟨x,hx⟩)
  have he := hg.cut_count (splitSet f)
  omega

omit [DecidableEq E] in
theorem feasible (hg : Core g) (t : E → 𝔽) :
    SubtourFeasible (graphPoint 4 (graph g t)) :=
  graphPoint_feasible 4 (by decide) _ (loopless hg t) (regular hg t) (four_cut hg t)

omit [Fintype V] [DecidableEq E] in
theorem graph_point_half (L : E → V × V) (x y : V) :
    ∃ m : ℕ, 2 * graphPoint 4 L x y = (m : ℝ) := by
  refine ⟨∑ e, ((if x = (L e).1 ∧ y = (L e).2 then 1 else 0) +
    if y = (L e).1 ∧ x = (L e).2 then 1 else 0),?_⟩
  simp [graphPoint,edgeInd,and_comm,← mul_assoc]
  ring

omit [DecidableEq E] in
theorem half (g : E → V × V) (t : E → 𝔽) (x y : City V) :
    ∃ m : ℕ, 2 * graphPoint 4 (graph g t) x y = (m : ℝ) :=
  graph_point_half _ _ _

#print axioms feasible
#print axioms half

end
end RailBridge.Rungs
