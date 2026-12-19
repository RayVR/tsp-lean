import TourHull

namespace FundamentalMatch
open Finset

/-- A point is in the convex hull of a half-integral set if and only if
each price vector has a point in the set with price at most the price of `a`. -/
theorem half_price_hull {I : Type} [Fintype I] [DecidableEq I]
    (P : (I → ℝ) → Prop) (a : I → ℝ) :
    (a ∈ convexHull ℝ {b : I → ℝ | (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧ P b}) ↔
      ∀ w : I → ℝ, ∃ b : I → ℝ,
        (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧ P b ∧ (∑ i, b i * w i) ≤ ∑ i, a i * w i := by
  let S : Set (I → ℝ) := {b | (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧ P b}
  change a ∈ convexHull ℝ S ↔ _
  constructor
  · intro ha w
    by_contra h
    have hsub : S ⊆ {x : I → ℝ | ∑ i, a i * w i < ∑ i, x i * w i} := fun b hb =>
      lt_of_not_ge fun hle => h ⟨b, hb.1, hb.2, hle⟩
    have hconv : Convex ℝ {x : I → ℝ | ∑ i, a i * w i < ∑ i, x i * w i} := by
      refine convex_halfSpace_gt ?_ _
      exact ⟨fun x y => by simp only [Pi.add_apply, add_mul, sum_add_distrib],
        fun c x => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]⟩
    exact lt_irrefl (∑ i, a i * w i) (convexHull_min hsub hconv ha)
  · intro h
    by_contra hnot
    have hfin : S.Finite := by
      have h0 : {b : I → ℝ | ∀ i, b i ∈ ({0, 1/2, 1} : Set ℝ)}.Finite :=
        Set.Finite.pi' fun _ => Set.toFinite _
      refine h0.subset fun b hb i => ?_
      simpa using hb.1 i
    obtain ⟨f, r, hr, hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
      hfin.isCompact_convexHull.isClosed hnot
    have hf : ∀ y : I → ℝ, f y = ∑ i, y i * f (Pi.single i 1) := by
      intro y
      have hy : y = ∑ i : I, y i • (Pi.single i (1 : ℝ) : I → ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hy]
      simp only [map_sum, map_smul, smul_eq_mul]
    obtain ⟨b, hb0, hPb, hle⟩ := h fun i => f (Pi.single i 1)
    rw [← hf b, ← hf a] at hle
    exact not_le_of_gt (hr.trans (hsep b (subset_convexHull ℝ _ ⟨hb0, hPb⟩))) hle

#print axioms half_price_hull

end FundamentalMatch
