import EqualityOrbit
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

open scoped BigOperators Matrix

namespace OrbitMinimax

section Minimax

variable {n m : Type*}

/-- Each feasible dual vector gives a lower bound on the sup norm of `EqualityOrbit.reweight A c y`. -/
theorem weak_duality [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (hz_ker : A *ᵥ z = 0) (hz_l1 : ∑ i, |z i| ≤ 1) :
    c ⬝ᵥ z ≤ ‖EqualityOrbit.reweight A c y‖ := by
  have hrew : EqualityOrbit.reweight A c y ⬝ᵥ z = c ⬝ᵥ z := by
    simpa using EqualityOrbit.obj_reweight A 0 c y z hz_ker
  rw [← hrew]
  calc
    EqualityOrbit.reweight A c y ⬝ᵥ z
        = ∑ i, EqualityOrbit.reweight A c y i * z i := rfl
    _ ≤ ∑ i, ‖EqualityOrbit.reweight A c y‖ * |z i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          EqualityOrbit.reweight A c y i * z i
              ≤ |EqualityOrbit.reweight A c y i * z i| := le_abs_self _
          _ = |EqualityOrbit.reweight A c y i| * |z i| := abs_mul _ _
          _ = ‖EqualityOrbit.reweight A c y i‖ * |z i| := by rw [Real.norm_eq_abs]
          _ ≤ ‖EqualityOrbit.reweight A c y‖ * |z i| :=
              mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (abs_nonneg _)
    _ = ‖EqualityOrbit.reweight A c y‖ * ∑ i, |z i| := by rw [← Finset.mul_sum]
    _ ≤ ‖EqualityOrbit.reweight A c y‖ * 1 :=
        mul_le_mul_of_nonneg_left hz_l1 (norm_nonneg _)
    _ = ‖EqualityOrbit.reweight A c y‖ := mul_one _

/-- Each gauge orbit has a primal witness `y` and a dual witness `z` with equal values. -/
theorem exists_minimax_witnesses [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℝ) (c : n → ℝ) :
    ∃ (y : m → ℝ) (z : n → ℝ),
      A *ᵥ z = 0 ∧ (∑ i, |z i| ≤ 1) ∧ ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z := by
  let R : Submodule ℝ (n → ℝ) := LinearMap.range (Matrix.mulVecLin Aᵀ)
  have hR_closed : IsClosed (R : Set (n → ℝ)) := R.closed_of_finiteDimensional
  haveI : IsClosed (R.toAddSubgroup : Set (n → ℝ)) := hR_closed
  have hR_nonempty : (R : Set (n → ℝ)).Nonempty := ⟨0, R.zero_mem⟩
  obtain ⟨r, hr_mem, hr_dist⟩ := hR_closed.exists_infDist_eq_dist hR_nonempty c
  rcases hr_mem with ⟨w, hw⟩
  let y : m → ℝ := -w
  have hy_norm :
      ‖EqualityOrbit.reweight A c y‖ = ‖(Submodule.Quotient.mk c : (n → ℝ) ⧸ R)‖ := by
    have hq : ‖(Submodule.Quotient.mk c : (n → ℝ) ⧸ R)‖ = Metric.infDist c (R : Set (n → ℝ)) :=
      QuotientAddGroup.norm_mk c
    rw [hq, hr_dist, dist_eq_norm]
    congr 1
    change c + Aᵀ *ᵥ (-w) = c - r
    rw [Matrix.mulVec_neg, ← sub_eq_add_neg, ← hw]
    rfl
  obtain ⟨g, hg_norm, hg_eval⟩ :=
    exists_dual_vector'' ℝ (Submodule.Quotient.mk c : (n → ℝ) ⧸ R)
  let ψ : (n → ℝ) →ₗ[ℝ] ℝ := g.toLinearMap.comp R.mkQ
  have hψ_bound : ∀ x : n → ℝ, |ψ x| ≤ ‖x‖ := by
    intro x
    have h1 : ‖g (Submodule.Quotient.mk x : (n → ℝ) ⧸ R)‖ ≤
        ‖g‖ * ‖(Submodule.Quotient.mk x : (n → ℝ) ⧸ R)‖ := g.le_opNorm _
    have h2 : ‖g‖ * ‖(Submodule.Quotient.mk x : (n → ℝ) ⧸ R)‖ ≤ 1 * ‖x‖ :=
      mul_le_mul hg_norm (Submodule.Quotient.norm_mk_le R x) (norm_nonneg _) zero_le_one
    simpa [ψ, Real.norm_eq_abs] using h1.trans h2
  let z : n → ℝ := fun i => ψ (Pi.single i (1 : ℝ))
  have hψ_dot : ∀ x : n → ℝ, ψ x = x ⬝ᵥ z := by
    intro x
    have hx : x = ∑ i : n, x i • (Pi.single i (1 : ℝ) : n → ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hz_ker : A *ᵥ z = 0 := by
    ext j
    have hj_mem : Aᵀ *ᵥ Pi.single j (1 : ℝ) ∈ R := ⟨Pi.single j (1 : ℝ), rfl⟩
    have hj_zero : ψ (Aᵀ *ᵥ Pi.single j (1 : ℝ)) = 0 := by
      change g (R.mkQ (Aᵀ *ᵥ Pi.single j (1 : ℝ))) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr hj_mem, map_zero]
    have hdot : (A *ᵥ z) j = (Aᵀ *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ z := by
      rw [EqualityOrbit.dotProduct_transpose_mulVec]
      simp [dotProduct, Pi.single_apply]
    rw [hdot, ← hψ_dot, hj_zero]
    rfl
  have hz_l1 : ∑ i, |z i| ≤ 1 := by
    let s : n → ℝ := fun i => if 0 ≤ z i then 1 else -1
    have hs_dot : s ⬝ᵥ z = ∑ i, |z i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [s]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hs_norm : ‖s‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      dsimp [s]
      split_ifs <;> simp
    calc
      ∑ i, |z i| = s ⬝ᵥ z := hs_dot.symm
      _ = ψ s := (hψ_dot s).symm
      _ ≤ |ψ s| := le_abs_self _
      _ ≤ ‖s‖ := hψ_bound s
      _ ≤ 1 := hs_norm
  refine ⟨y, z, hz_ker, hz_l1, ?_⟩
  have hg_eval' : g (Submodule.Quotient.mk c : (n → ℝ) ⧸ R) =
      ‖(Submodule.Quotient.mk c : (n → ℝ) ⧸ R)‖ := by
    simpa using hg_eval
  rw [hy_norm, ← hg_eval']
  exact hψ_dot c

/-- The witnesses `y` and `z` give the minimum sup norm on the orbit and the maximum dual value. -/
theorem orbit_minimax [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℝ) (c : n → ℝ) :
    ∃ (y : m → ℝ) (z : n → ℝ),
      A *ᵥ z = 0 ∧
      (∑ i, |z i| ≤ 1) ∧
      ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z ∧
      (∀ y' : m → ℝ, ‖EqualityOrbit.reweight A c y‖ ≤ ‖EqualityOrbit.reweight A c y'‖) ∧
      (∀ z' : n → ℝ, A *ᵥ z' = 0 → (∑ i, |z' i| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z) := by
  obtain ⟨y, z, hz_ker, hz_l1, heq⟩ := exists_minimax_witnesses A c
  refine ⟨y, z, hz_ker, hz_l1, heq, ?_, ?_⟩
  · intro y'
    rw [heq]
    exact weak_duality A c y' z hz_ker hz_l1
  · intro z' hz'_ker hz'_l1
    rw [← heq]
    exact weak_duality A c y z' hz'_ker hz'_l1

/-- The infimum of orbit sup norms is equal to the supremum of feasible dual values. -/
theorem iInf_norm_reweight_eq_sSup [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℝ) (c : n → ℝ) :
    (⨅ y : m → ℝ, ‖EqualityOrbit.reweight A c y‖) =
      sSup { v : ℝ | ∃ z : n → ℝ, A *ᵥ z = 0 ∧ (∑ i, |z i| ≤ 1) ∧ v = c ⬝ᵥ z } := by
  obtain ⟨y, z, hz_ker, hz_l1, heq, hmin, hmax⟩ := orbit_minimax A c
  have hinf : (⨅ y' : m → ℝ, ‖EqualityOrbit.reweight A c y'‖) =
      ‖EqualityOrbit.reweight A c y‖ := by
    refine le_antisymm ?_ (le_ciInf hmin)
    exact ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ norm_nonneg _⟩ y
  have hsup :
      sSup { v : ℝ | ∃ z' : n → ℝ, A *ᵥ z' = 0 ∧ (∑ i, |z' i| ≤ 1) ∧ v = c ⬝ᵥ z' } =
        c ⬝ᵥ z := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨c ⬝ᵥ z, z, hz_ker, hz_l1, rfl⟩ ?_
      rintro v ⟨z', hz'_ker, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_l1
    · refine le_csSup ?_ ⟨z, hz_ker, hz_l1, rfl⟩
      refine ⟨c ⬝ᵥ z, ?_⟩
      rintro v ⟨z', hz'_ker, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_l1
  rw [hinf, hsup, heq]

end Minimax

end OrbitMinimax

#print axioms OrbitMinimax.weak_duality
#print axioms OrbitMinimax.exists_minimax_witnesses
#print axioms OrbitMinimax.orbit_minimax
#print axioms OrbitMinimax.iInf_norm_reweight_eq_sSup
