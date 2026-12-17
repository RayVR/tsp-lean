import RootAction
import Mathlib.LinearAlgebra.AffineSpace.Combination

namespace EquivariantPSD

open Matrix

private theorem posSemidef_smul_nonneg {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    simp only [starRingEnd_apply, star_trivial]
    rw [hA.1.eq]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg hc (hA.2 v)

private theorem posSemidef_sum {G I : Type*} [Fintype G] [Fintype I]
    (A : G → Matrix I I ℝ) (hA : ∀ g, (A g).PosSemidef) :
    (∑ g, A g).PosSemidef := by
  classical
  simpa using
    Finset.sum_induction A (fun s : Matrix I I ℝ => s.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun g _ => hA g)

private theorem centroid_eq_smul_sum {G I : Type*} [Fintype G] [Group G]
    [Fintype I] (A : G → Matrix I I ℝ) :
    Finset.centroid ℝ Finset.univ A =
      (Fintype.card G : ℝ)⁻¹ • ∑ g, A g := by
  rw [Finset.centroid_def]
  rw [Finset.affineCombination_eq_linear_combination]
  · simpa using
      (Finset.smul_sum (r := (Fintype.card G : ℝ)⁻¹)
        (f := A) (s := Finset.univ)).symm
  · exact Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ
      Finset.univ_nonempty

theorem orbit_average {G I X : Type*} [Fintype G] [Group G]
    [Fintype I] [DecidableEq I]
    (R : G →* Matrix I I ℝ) (tau : G →* Equiv.Perm X)
    (K : X → AffineSubspace ℝ (Matrix I I ℝ))
    (hex : ∀ x, ∃ Y, Y ∈ K x ∧ Y.PosSemidef)
    (hmap : ∀ g x Y, Y ∈ K x → Y.PosSemidef →
      R g * Y * (R g)ᵀ ∈ K (tau g x)) :
    ∃ A : X → Matrix I I ℝ,
      (∀ x, A x ∈ K x) ∧
      (∀ x, (A x).PosSemidef) ∧
      ∀ g x, A (tau g x) = R g * A x * (R g)ᵀ := by
  classical
  let Y : X → Matrix I I ℝ := fun x => Classical.choose (hex x)
  have hYK : ∀ x, Y x ∈ K x := fun x => (Classical.choose_spec (hex x)).1
  have hYpsd : ∀ x, (Y x).PosSemidef := fun x =>
    (Classical.choose_spec (hex x)).2
  let Z : X → G → Matrix I I ℝ := fun x g =>
    R g * Y (tau g⁻¹ x) * (R g)ᵀ
  let A : X → Matrix I I ℝ := fun x => Finset.centroid ℝ Finset.univ (Z x)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x
    apply (affineSpan_le.mpr ?_)
    · exact centroid_mem_affineSpan_of_nonempty ℝ (Z x) Finset.univ_nonempty
    · rintro _ ⟨g, rfl⟩
      simpa [Z] using hmap g (tau g⁻¹ x) (Y (tau g⁻¹ x))
        (hYK (tau g⁻¹ x)) (hYpsd (tau g⁻¹ x))
  · intro x
    rw [show A x = Finset.centroid ℝ Finset.univ (Z x) from rfl,
      centroid_eq_smul_sum]
    apply posSemidef_smul_nonneg (posSemidef_sum (Z x) ?_)
    · positivity
    · intro g
      simpa [Z, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hYpsd (tau g⁻¹ x)).mul_mul_conjTranspose_same (R g)
  · intro h x
    rw [show A (tau h x) = Finset.centroid ℝ Finset.univ (Z (tau h x)) from rfl,
      show A x = Finset.centroid ℝ Finset.univ (Z x) from rfl]
    rw [centroid_eq_smul_sum, centroid_eq_smul_sum]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (Z (tau h x))]
    apply Finset.sum_congr rfl
    intro g _
    simp only [Z, MonoidHom.map_mul, Equiv.mulLeft]
    simp [Matrix.transpose_mul, mul_assoc]

#print axioms orbit_average

end EquivariantPSD
