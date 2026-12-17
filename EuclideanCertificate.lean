import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Push

open scoped BigOperators

namespace TSPEuclideanRealization

def weightedSquaredDistance {City Axis : Type*} [Fintype Axis] (rows : City → Axis → ℚ) (pivots : Axis → ℚ)
    (i j : City) : ℚ :=
  ∑ k : Axis, (rows i k - rows j k) ^ 2 * pivots k

noncomputable def coordinate {City Axis : Type*} [Fintype Axis] (rows : City → Axis → ℚ) (pivots : Axis → ℚ)
    (i : City) : EuclideanSpace ℝ Axis :=
  (WithLp.equiv 2 (Axis → ℝ)).symm
    (fun k => (rows i k : ℝ) * Real.sqrt (pivots k : ℝ))

theorem coordinate_dist {City Axis : Type*} [Fintype Axis] (w : City → City → ℚ) (rows : City → Axis → ℚ) (pivots : Axis → ℚ)
    (hp : ∀ k, 0 ≤ pivots k) (hw : ∀ i j, 0 ≤ w i j)
    (hSq : ∀ i j, weightedSquaredDistance rows pivots i j = w i j ^ 2)
    (i j : City) : dist (coordinate rows pivots i) (coordinate rows pivots j) = (w i j : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change Real.sqrt (∑ k : Axis,
    ((rows i k : ℝ) * Real.sqrt (pivots k : ℝ) -
      (rows j k : ℝ) * Real.sqrt (pivots k : ℝ)) ^ 2) = (w i j : ℝ)
  have hSum :
      (∑ k : Axis, ((rows i k : ℝ) * Real.sqrt (pivots k : ℝ) -
        (rows j k : ℝ) * Real.sqrt (pivots k : ℝ)) ^ 2) =
      ∑ k : Axis, ((rows i k : ℝ) - (rows j k : ℝ)) ^ 2 * (pivots k : ℝ) := by
    apply Finset.sum_congr rfl
    intro k _
    have hp' : 0 ≤ (pivots k : ℝ) := by exact_mod_cast hp k
    rw [← sub_mul, mul_pow, Real.sq_sqrt hp']
  have hReal :
      (∑ k : Axis, ((rows i k : ℝ) - (rows j k : ℝ)) ^ 2 * (pivots k : ℝ)) =
        (w i j : ℝ) ^ 2 := by
    have h := congrArg (fun a : ℚ => (a : ℝ)) (hSq i j)
    push_cast [weightedSquaredDistance] at h
    exact h
  have hNonneg : 0 ≤ (w i j : ℝ) := by exact_mod_cast hw i j
  rw [hSum, hReal, Real.sqrt_sq hNonneg]


end TSPEuclideanRealization

