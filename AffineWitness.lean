import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic

/-!
# An affine witness from a normalized functional

The coordinate weights of a normalized functional define one affine
combination of the indexed points.
-/

namespace EquivariantPSD

open Finset

noncomputable section

variable {Omega E : Type} [Fintype Omega] [DecidableEq Omega]
    [AddCommGroup E] [Module ℝ E]

private def delta (x : Omega) : Omega → ℝ :=
  Pi.single x 1

/-- A normalized functional determines an affine witness in each affine subspace that contains the points. -/
theorem exists_affine_witness (p : Omega → E) (μ : (Omega → ℝ) →ₗ[ℝ] ℝ)
    (hμ : μ 1 = 1) :
    ∃ y : E,
      (∀ l : E →ᵃ[ℝ] ℝ, l y = μ (l ∘ p)) ∧
      ∀ U : AffineSubspace ℝ E, (∀ x, p x ∈ U) → y ∈ U := by
  let w : Omega → ℝ := fun x ↦ μ (delta x)
  have hdelta : (∑ x, delta x) = (1 : Omega → ℝ) := by
    funext i
    simp [delta]
  have hw : ∑ x, w x = 1 := by
    calc
      ∑ x, w x = μ (∑ x, delta x) := by
        simp only [w]
        exact (map_sum μ (fun x ↦ delta x) Finset.univ).symm
      _ = μ 1 := by rw [hdelta]
      _ = 1 := hμ
  let y := Finset.univ.affineCombination ℝ p w
  refine ⟨y, ?_, ?_⟩
  · intro l
    rw [show l y = Finset.univ.affineCombination ℝ (l ∘ p) w from
      Finset.map_affineCombination Finset.univ p w hw l]
    rw [Finset.affineCombination_eq_linear_combination Finset.univ (l ∘ p) w hw]
    change (∑ x, w x • l (p x)) = μ (l ∘ p)
    calc
      ∑ x, w x • l (p x) = ∑ x, l (p x) • μ (delta x) := by
        apply sum_congr rfl
        intro x _
        dsimp [w]
        simp [smul_eq_mul, mul_comm]
      _ = ∑ x, μ (l (p x) • delta x) := by
        apply sum_congr rfl
        intro x _
        rw [μ.map_smul]
      _ = μ (∑ x, l (p x) • delta x) := by
        rw [map_sum μ (fun x ↦ l (p x) • delta x) Finset.univ]
      _ = μ (l ∘ p) := by
        congr 1
        funext i
        rw [Fintype.sum_apply]
        simp only [delta, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        calc
          ∑ x, l (p x) * (Pi.single x (1 : ℝ) : Omega → ℝ) i =
              ∑ x, (Pi.single x (l (p x) : ℝ) : Omega → ℝ) i := by
            apply sum_congr rfl
            intro x _
            by_cases hxi : x = i
            · subst x
              simp
            · simp [Pi.single_apply, hxi]
          _ = l (p i) := Fintype.sum_pi_single i (fun x ↦ l (p x))
  · intro U hp
    apply (affineSpan_le.mpr ?_)
      (affineCombination_mem_affineSpan hw p)
    rintro _ ⟨x, rfl⟩
    exact hp x

#print axioms exists_affine_witness

end

end EquivariantPSD
