import CircleLinks

/-!
# Cost bound for `linkedEdges`

This file gives an upper bound on the cost of `linkedEdges` with the parity correction on `U`.
-/

namespace FundamentalMatch

open Finset FractionalCuts

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {pi : W → F} {M : W → W}

/-- The price includes a parity correction only on the selected circles. -/
noncomputable def circlePrice (pi : W → F) (v : (I × Bool × Bool) ≃ W)
    (M : W → W) (U : Finset F) (S T : Finset I) (D : Finset (I × Bool))
    (c : W → W → ℝ) : ℝ :=
  (∑ p, (1 + (if pi p ∈ U then (1:ℝ) else 0) / 2) * c p (M p)) / 2 +
  ∑ i, ((∑ b, ((if i ∉ S ∧ (i,b) ∉ D then (1:ℝ) else 0) +
          (if pi (v (i,b,false)) ∈ U then (1:ℝ) else 0) / 2) *
            c (v (i,b,false)) (v (i,b,true))) +
    ((if i ∈ S then (1:ℝ) else 0) + (if i ∈ T then (1:ℝ) else 0) / 2) *
      ∑ b, c (v (i,false,b)) (v (i,true,b)))

omit [DecidableEq W] [Fintype F] in
/-- The sum of the cost of `linkedEdges` and the parity correction on `U` is not more than `circlePrice`. -/
theorem linked_price {E : Type} [Fintype E] (m : E → W × W)
    (U : Finset F) (S T : Finset I) (D : Finset (I × Bool))
    (b : ↥T → W × W)
    (c : W → W → ℝ) (hm : (∑ e, c (m e).1 (m e).2) = (∑ p, c p (M p)) / 2)
    (hb : (∑ i, c (b i).1 (b i).2) ≤ (∑ i ∈ T, ∑ a, c (v (i,false,a)) (v (i,true,a))) / 2) :
    (∑ e, c (linkedEdges v m S T D b e).1 (linkedEdges v m S T D b e).2) +
      ((∑ p, if pi p ∈ U then c p (M p) else 0) / 2 +
      ∑ i, ∑ t, if pi (v (i,t,false)) ∈ U then c (v (i,t,false)) (v (i,t,true)) else 0) / 2 ≤
        circlePrice pi v M U S T D c := by
  have hlinks :
      (∑ e, c (linkedEdges v m S T D b e).1 (linkedEdges v m S T D b e).2) =
        (∑ e, c (m e).1 (m e).2) +
        (∑ i, ∑ t, if i ∉ S ∧ (i,t) ∉ D then c (v (i,t,false)) (v (i,t,true)) else 0) +
        (∑ i ∈ S, ∑ t, c (v (i,false,t)) (v (i,true,t))) +
        (∑ i, c (b i).1 (b i).2) := by
    simp only [linkedEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hheavy :
        (∑ x : ↥(heavySlots S D), c (v (x.val.1,x.val.2,false)) (v (x.val.1,x.val.2,true))) =
          ∑ i, ∑ t, if i ∉ S ∧ (i,t) ∉ D then c (v (i,t,false)) (v (i,t,true)) else 0 := by
      rw [sum_coe_sort (heavySlots S D)
        (fun x => c (v (x.1,x.2,false)) (v (x.1,x.2,true))),
        heavySlots, sum_filter, Fintype.sum_prod_type]
    have hswitch :
        (∑ x : ↥S × Bool, c (v (x.1.val,false,x.2)) (v (x.1.val,true,x.2))) =
          ∑ i ∈ S, ∑ t, c (v (i,false,t)) (v (i,true,t)) := by
      rw [Fintype.sum_prod_type]
      exact sum_coe_sort S (fun i => ∑ t, c (v (i,false,t)) (v (i,true,t)))
    rw [hheavy, hswitch]
    ring
  have hM :
      (∑ p, (1 + (if pi p ∈ U then (1:ℝ) else 0) / 2) * c p (M p)) / 2 =
        (∑ p, c p (M p)) / 2 + ((∑ p, if pi p ∈ U then c p (M p) else 0) / 2) / 2 := by
    have h1 :
        (∑ p, (1 + (if pi p ∈ U then (1:ℝ) else 0) / 2) * c p (M p)) =
          (∑ p, c p (M p)) + (∑ p, if pi p ∈ U then c p (M p) else 0) / 2 := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [h1]
    ring
  have hH :
      (∑ i, ∑ t, ((if i ∉ S ∧ (i,t) ∉ D then (1:ℝ) else 0) +
          (if pi (v (i,t,false)) ∈ U then (1:ℝ) else 0) / 2) *
            c (v (i,t,false)) (v (i,t,true))) =
        (∑ i, ∑ t, if i ∉ S ∧ (i,t) ∉ D then c (v (i,t,false)) (v (i,t,true)) else 0) +
        (∑ i, ∑ t, if pi (v (i,t,false)) ∈ U then c (v (i,t,false)) (v (i,t,true)) else 0) / 2 := by
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hL :
      (∑ i, ((if i ∈ S then (1:ℝ) else 0) + (if i ∈ T then (1:ℝ) else 0) / 2) *
          ∑ t, c (v (i,false,t)) (v (i,true,t))) =
        (∑ i ∈ S, ∑ t, c (v (i,false,t)) (v (i,true,t))) +
        (∑ i ∈ T, ∑ t, c (v (i,false,t)) (v (i,true,t))) / 2 := by
    have hS :
        (∑ i ∈ S, ∑ t, c (v (i,false,t)) (v (i,true,t))) =
          ∑ i, if i ∈ S then ∑ t, c (v (i,false,t)) (v (i,true,t)) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hT :
        (∑ i ∈ T, ∑ t, c (v (i,false,t)) (v (i,true,t))) =
          ∑ i, if i ∈ T then ∑ t, c (v (i,false,t)) (v (i,true,t)) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hS, hT, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  unfold circlePrice
  rw [sum_add_distrib, hM, hH, hL, hlinks, hm]
  linarith

#print axioms linked_price

end FundamentalMatch
