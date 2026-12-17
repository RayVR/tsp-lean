import RootAction

/-!
The inverse change of coordinates preserves the matrices and their inner product.
-/

namespace EquivariantPSD

open Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Inverse congruences preserve PSD matrices and their trace pairing. -/
theorem congruence_trace
    {S T M B : Matrix I I ℝ}
    (hTS : T * S = 1)
    (hM : M.PosSemidef) (hB : B.PosSemidef) :
    (S * M * Sᵀ).PosSemidef ∧
      (Tᵀ * B * T).PosSemidef ∧
      trace ((S * M * Sᵀ) * (Tᵀ * B * T)) = trace (M * B) := by
  have hSM : (S * M * Sᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hM.mul_mul_conjTranspose_same S
  have hTB : (Tᵀ * B * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hB.conjTranspose_mul_mul_same T
  have ht : Sᵀ * Tᵀ = (1 : Matrix I I ℝ) := by
    rw [← transpose_mul,hTS,transpose_one]
  refine ⟨hSM,hTB,?_⟩
  calc
    trace ((S * M * Sᵀ) * (Tᵀ * B * T)) =
        trace (S * M * (Sᵀ * Tᵀ) * B * T) := by
          congr 1
          noncomm_ring
    _ = trace (S * (M * B) * T) := by rw [ht]; noncomm_ring
    _ = trace (T * S * (M * B)) := trace_mul_cycle S (M * B) T
    _ = trace (M * B) := by rw [hTS,one_mul]

/-- An inverse congruence transports a conjugation action. -/
theorem action_congruence
    {S T R M : Matrix I I ℝ}
    (hTS : T * S = 1) :
    S * (R * M * Rᵀ) * Sᵀ =
      (S * R * T) * (S * M * Sᵀ) * (S * R * T)ᵀ := by
  have ht : Sᵀ * Tᵀ = (1 : Matrix I I ℝ) := by
    rw [← transpose_mul,hTS,transpose_one]
  rw [transpose_mul,transpose_mul]
  calc
    S * (R * M * Rᵀ) * Sᵀ =
        S * R * (T * S) * M * (Sᵀ * Tᵀ) * Rᵀ * Sᵀ := by
          rw [hTS,ht]
          noncomm_ring
    _ = S * R * T * (S * M * Sᵀ) * (Tᵀ * (Rᵀ * Sᵀ)) := by
      noncomm_ring

#print axioms congruence_trace
#print axioms action_congruence

end

end EquivariantPSD
