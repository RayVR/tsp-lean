import RootAction
import Mathlib.Data.Matrix.Bilinear

/-!
The `Matrix.trace` tests prove that a symmetric matrix with entries in `ℝ` is positive semidefinite.
-/

namespace EquivariantPSD

open Matrix

noncomputable section

variable {I : Type} [Fintype I]

/-- The map `M ↦ trace (M * B)` is linear and affine. -/
def traceMulLinear (B : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] ℝ :=
  (traceLinearMap I ℝ ℝ).comp (mulRightLinearMap I ℝ B)

@[simp]
theorem traceMulLinear_apply (B M : Matrix I I ℝ) :
    traceMulLinear B M = trace (M * B) := by
  rfl

/-- Nonnegative results for all PSD test matrices imply that the symmetric matrix is PSD. -/
theorem posSemidef_of_trace_mul_nonneg
    {M : Matrix I I ℝ} (hM : Mᵀ = M)
    (htrace : ∀ B : Matrix I I ℝ, B.PosSemidef → 0 ≤ trace (M * B)) :
    M.PosSemidef := by
  refine ⟨?_,?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hM
  · intro x
    let B : Matrix I I ℝ := fun i j => x i * x j
    have hB : B.PosSemidef := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [conjTranspose_apply, star_trivial, B]
        ring
      · intro y
        have hquad : dotProduct (star y) (B *ᵥ y) =
            (∑ i, x i * y i) ^ 2 := by
          simp only [dotProduct, mulVec, B, star_trivial, Finset.mul_sum,
            Finset.sum_mul, sq]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hquad]
        exact sq_nonneg _
    have hnonneg := htrace B hB
    have heq : trace (M * B) = dotProduct x (M *ᵥ x) := by
      change (∑ i, ∑ j, M i j * (x j * x i)) =
        ∑ i, x i * ∑ j, M i j * x j
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq] at hnonneg
    simpa only [Pi.star_apply,starRingEnd_apply] using hnonneg

#print axioms traceMulLinear_apply
#print axioms posSemidef_of_trace_mul_nonneg

end

end EquivariantPSD
