import CongruenceMetric

/-!
# Orthogonal coordinates for a finite-group representation

The square root of the invariant positive definite form conjugates the
representation to an orthogonal action.
-/

namespace EquivariantPSD

open Matrix

noncomputable section

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

/-- A finite real matrix representation is conjugate to an orthogonal one. -/
theorem exists_orthogonal_coordinates (R : G →* Matrix I I ℝ) :
    ∃ S T : Matrix I I ℝ,
      T * S = 1 ∧ S * T = 1 ∧
      ∀ g, (S * R g * T)ᵀ * (S * R g * T) = 1 ∧
        (S * R g * T) * (S * R g * T)ᵀ = 1 := by
  let H := congruenceForm R
  have hH : H.PosDef := congruenceForm_posDef R
  let hPSD : H.PosSemidef := hH.posSemidef
  let S := hPSD.sqrt
  let T := S⁻¹
  have hSS : S * S = H := hPSD.sqrt_mul_self
  have hdet : S.det * S.det = H.det := by
    rw [← Matrix.det_mul, hSS]
  have hdetS : S.det ≠ 0 := by
    intro hz
    have hzero : H.det = 0 := by rw [← hdet, hz, zero_mul]
    exact (ne_of_gt hH.det_pos) hzero
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdetS
  have hTS : T * S = 1 := by
    exact Matrix.nonsing_inv_mul S hunit
  have hST : S * T = 1 := by
    exact Matrix.mul_nonsing_inv S hunit
  have hSsymm : Sᵀ = S := by
    have hs := hPSD.posSemidef_sqrt.isHermitian
    simpa [S, Matrix.conjTranspose, RCLike.star_def] using hs
  have hTsymm : Tᵀ = T := by
    dsimp [T]
    rw [Matrix.transpose_nonsing_inv, hSsymm]
  refine ⟨S, T, hTS, hST, ?_⟩
  intro g
  have hinv : (R g)ᵀ * H * R g = H := congruenceForm_invariant R g
  have horth : (S * R g * T)ᵀ * (S * R g * T) = 1 := by
    calc
      (S * R g * T)ᵀ * (S * R g * T) =
          T * ((R g)ᵀ * (S * S) * R g) * T := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hSsymm, hTsymm]
        simp [mul_assoc]
      _ = T * ((R g)ᵀ * H * R g) * T := by rw [hSS]
      _ = T * H * T := by rw [hinv]
      _ = T * (S * S) * T := by rw [hSS]
      _ = 1 := by simp [mul_assoc, hTS, hST]
  exact ⟨horth, Matrix.mul_eq_one_comm.mp horth⟩

#print axioms exists_orthogonal_coordinates

end

end EquivariantPSD
