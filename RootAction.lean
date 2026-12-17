import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Orthogonal action on positive roots

An orthogonal change of basis commutes with the positive semidefinite square root.
The trace of a PSD product is a sum of squares.
-/

namespace EquivariantPSD

open Matrix Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- An orthogonal change of basis commutes with the PSD square root. -/
theorem sqrt_conjugate {A B R : Matrix I I ℝ} (hA : PosSemidef A) (hB : PosSemidef B)
    (hRtR : Rᵀ * R = 1) (_hRRt : R * Rᵀ = 1) (hAB : A = R * B * Rᵀ) :
    hA.sqrt = R * hB.sqrt * Rᵀ := by
  let C := R * hB.sqrt * Rᵀ
  have hC : PosSemidef C := by
    have h := hB.posSemidef_sqrt.mul_mul_conjTranspose_same R
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using h
  have hsB : hB.sqrt * hB.sqrt = B := hB.sqrt_mul_self
  have hC2 : C ^ 2 = A := by
    dsimp only [C]
    rw [pow_two]
    calc
      (R * hB.sqrt * Rᵀ) * (R * hB.sqrt * Rᵀ) =
          R * hB.sqrt * (Rᵀ * R) * hB.sqrt * Rᵀ := by noncomm_ring
      _ = R * (hB.sqrt * hB.sqrt) * Rᵀ := by rw [hRtR]; noncomm_ring
      _ = R * B * Rᵀ := congrArg (fun X ↦ R * X * Rᵀ) hsB
      _ = A := hAB.symm
  exact (hC.eq_sqrt_of_sq_eq hA hC2).symm

/-- The trace of a PSD product is the squared Frobenius norm of the root product. -/
theorem trace_mul_eq_sum_sq {A B : Matrix I I ℝ} (hA : PosSemidef A)
    (hB : PosSemidef B) :
    trace (A * B) = ∑ i, ∑ j, (hA.sqrt * hB.sqrt) i j ^ 2 := by
  let X := hA.sqrt * hB.sqrt
  have hAt : hA.sqrtᵀ = hA.sqrt := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef_sqrt.isHermitian.eq
  have hBt : hB.sqrtᵀ = hB.sqrt := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hB.posSemidef_sqrt.isHermitian.eq
  have hsA : hA.sqrt * hA.sqrt = A := hA.sqrt_mul_self
  have hsB : hB.sqrt * hB.sqrt = B := hB.sqrt_mul_self
  have hmatrix : Xᵀ * X = hB.sqrt * A * hB.sqrt := by
    dsimp only [X]
    rw [transpose_mul, hAt, hBt]
    calc
      (hB.sqrt * hA.sqrt) * (hA.sqrt * hB.sqrt) =
          hB.sqrt * (hA.sqrt * hA.sqrt) * hB.sqrt := by noncomm_ring
      _ = hB.sqrt * A * hB.sqrt := by rw [hsA]
  calc
    trace (A * B) = trace (hB.sqrt * A * hB.sqrt) := by
      calc
        trace (A * B) = trace (A * (hB.sqrt * hB.sqrt)) := by rw [hsB]
        _ = trace (hB.sqrt * A * hB.sqrt) := by
          rw [trace_mul_cycle', mul_assoc]
    _ = trace (Xᵀ * X) := by rw [hmatrix]
    _ = ∑ i, ∑ j, X j i ^ 2 := by
      unfold trace
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      change X j i * X j i = X j i ^ 2
      ring
    _ = ∑ i, ∑ j, X i j ^ 2 := sum_comm
    _ = ∑ i, ∑ j, (hA.sqrt * hB.sqrt) i j ^ 2 := by rfl

#print axioms sqrt_conjugate
#print axioms trace_mul_eq_sum_sq

end

end EquivariantPSD
