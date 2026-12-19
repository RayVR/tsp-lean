import SquareLinear

/-!
# Cost of opposite edge pairs on squares

The cost of a square table is the sum of the matching cost and the weighted pair costs of the squares.
One global choice of a side gives one light edge for each quotient edge.
Its total cost is not more than one half of the light pair cost.
-/

namespace FundamentalMatch

open Finset FractionalCuts

/-- The objective of a square table is the sum of the matching cost and the pair costs of the squares. -/
theorem square_pair_cost {I W : Type} [Fintype I] [Fintype W] [DecidableEq W]
    (v : (I × Bool × Bool) ≃ W) (M H L : W → W)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (a : I → ℝ) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) :
    objective c (squareTable v M H L a) = (∑ p, c p (M p)) / 2 +
      ∑ i, ((1-a i) * (∑ b, c (v (i,b,false)) (v (i,b,true))) +
        a i * (∑ d, c (v (i,false,d)) (v (i,true,d)))) := by
  obtain ⟨w, hwd, hobj⟩ := square_objective v M H L c
  rw [hobj, objective_table]
  have hH : (∑ p, c p (H p)) / 2 = ∑ i, ∑ b, c (v (i,b,false)) (v (i,b,true)) := by
    rw [← Equiv.sum_comp v (fun p => c p (H p)), Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type, hv, Fintype.sum_bool, Bool.not_true, Bool.not_false]
    rw [cs (v (i,true,true)) (v (i,true,false)), cs (v (i,false,true)) (v (i,false,false))]
    ring
  have hw_eq (i : I) :
      w i = (∑ d, c (v (i,false,d)) (v (i,true,d))) -
        (∑ b, c (v (i,b,false)) (v (i,b,true))) := by
    rw [hwd i]
    simp only [Fintype.sum_prod_type, hv, hw, Fintype.sum_bool, Bool.not_true, Bool.not_false]
    rw [cs (v (i,true,true)) (v (i,false,true)), cs (v (i,true,false)) (v (i,false,false)),
      cs (v (i,true,true)) (v (i,true,false)), cs (v (i,false,true)) (v (i,false,false))]
    ring
  have hbase : ((∑ p, c p (M p)) + (1 - 0) * (∑ p, c p (H p)) + 0 * (∑ p, c p (L p))) / 2 =
      (∑ p, c p (M p)) / 2 + (∑ p, c p (H p)) / 2 := by ring
  rw [hbase, hH, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hw_eq i]
  ring

/-- One global choice gives a light edge for each copy of a quotient edge.
Its total cost is not more than one half of the light pair cost. -/
theorem square_light_edges {I W F B : Type}
    {v : (I × Bool × Bool) ≃ W} {H : W → W} {pi : W → F}
    (hHi : Internal pi H) (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (idx : B → I) (T : Finset B) (c : W → W → ℝ) :
    ∃ d : ↥T → W × W,
      (∀ i, (pi (d i).1, pi (d i).2) = squareEnds v pi (idx i.val)) ∧
      (∑ i, c (d i).1 (d i).2) ≤ (∑ i ∈ T, ∑ a, c (v (idx i,false,a)) (v (idx i,true,a))) / 2 := by
  have hpi (i : I) (b : Bool) : pi (v (i,b,true)) = pi (v (i,b,false)) := by
    simpa [hv i b false] using hHi (v (i,b,false))
  have hsum : (∑ i ∈ T, ∑ a, c (v (idx i,false,a)) (v (idx i,true,a))) =
      (∑ i ∈ T, c (v (idx i,false,true)) (v (idx i,true,true))) +
        (∑ i ∈ T, c (v (idx i,false,false)) (v (idx i,true,false))) := by
    simp only [Fintype.sum_bool, sum_add_distrib]
  rcases le_total
      (∑ i ∈ T, c (v (idx i,false,false)) (v (idx i,true,false)))
      (∑ i ∈ T, c (v (idx i,false,true)) (v (idx i,true,true))) with hle | hle
  · refine ⟨fun i => (v (idx i.val,false,false), v (idx i.val,true,false)), fun _ => rfl, ?_⟩
    rw [Finset.sum_coe_sort T (fun i => c (v (idx i,false,false)) (v (idx i,true,false))), hsum]
    linarith
  · refine ⟨fun i => (v (idx i.val,false,true), v (idx i.val,true,true)), ?_, ?_⟩
    · intro i
      simp [squareEnds, hpi]
    · rw [Finset.sum_coe_sort T (fun i => c (v (idx i,false,true)) (v (idx i,true,true))), hsum]
      linarith

#print axioms square_pair_cost
#print axioms square_light_edges

end FundamentalMatch
