import OrbitAverage
import LiftPoint
import PermutationGap

/-!
# An exponential lower bound for symmetric semidefinite lifts of the metric tour problem

Each permutation has a nonempty fiber of positive semidefinite matrices in one affine slice.
A finite matrix group transports the fibers and realizes all even changes of city labels.
The action permits general congruences. One metric gives a constant gap for all small lifts.
-/

namespace DoubleOrder
open EquivariantPSD Equiv TripleMetric Matrix
noncomputable section

variable {n k : ℕ} [NeZero n] [LinearOrder (City (Point n))]

/-- A metric for which each small symmetric lift admits a point cheaper than all tours. -/
theorem symmetric_lift_gap (hk : 1 ≤ k) (hsize : 2^65*(8*(4*(2*k)*5365)) ≤ n) :
    Fintype.card (Label n) = 41772*n ∧
    ∃ c : Label n → Label n → ℝ,
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 0 < c u v) ∧
      (∀ u v, c u v = c v u) ∧ (∀ u v w, c u w ≤ c u v + c v w) ∧
      (∀ σ, (1+1/2005056) * (62658*(n:ℝ)) ≤ price c σ) ∧
      ∀ (I G : Type) [Fintype I] [DecidableEq I] [_root_.Group G] [Fintype G],
        Fintype.card I < 2^k →
        ∀ (R : G →* Matrix I I ℝ) (τ : G →* Perm (Label n ≃ Position n)),
        (∀ g : Perm (Label n), Perm.sign g = 1 → ∃ h, τ h = relabel _ _ g) →
        ∀ (U : AffineSubspace ℝ (Matrix I I ℝ))
          (K : (Label n ≃ Position n) → AffineSubspace ℝ (Matrix I I ℝ))
          (l : Matrix I I ℝ →ᵃ[ℝ] ℝ),
        (∀ σ, ∃ Y, Y ∈ K σ ∧ Y.PosSemidef) →
        (∀ σ Y, Y ∈ K σ → Y.PosSemidef → Y ∈ U ∧ l Y = price c σ) →
        (∀ h σ Y, Y ∈ K σ → Y.PosSemidef → R h * Y * (R h)ᵀ ∈ K (τ h σ)) →
        ∃ Y ∈ U, Y.PosSemidef ∧ l Y = 62658*(n:ℝ) := by
  classical
  obtain ⟨hn,hcard,c,ν,W,hdiag,hp,hs,ht,hprice,hν,h1,hpos,hloc⟩ :=
    permutation_gap hk hsize
  refine ⟨hn,c,hdiag,hp,hs,ht,hprice,?_⟩
  intro I G _ _ _ _ hI R τ hall U K l hex hslice hmove
  obtain ⟨A,hK,hA,heq⟩ := orbit_average R τ K hex hmove
  have he (g : Perm (Label n)) (hg : Perm.sign g = 1) :
      ∃ h : G, ∀ σ, A (relabel _ _ g σ) = R h * A σ * (R h)ᵀ := by
    obtain ⟨h,hh⟩ := hall g hg
    exact ⟨h,fun σ => by rw [← hh,heq]⟩
  have hd : Fintype.card I ^ 2 < 2^(2*k) := by
    rw [Nat.mul_comm 2 k,pow_mul]
    exact Nat.pow_lt_pow_left hI (by decide)
  obtain ⟨Y,hY,hl,hU⟩ := lift_point hcard (relabel _ _) W hloc ν h1 hpos R A hA he hd
  have hactual (σ) := hslice σ _ (hK σ) (hA σ)
  refine ⟨Y,hU U (fun σ => (hactual σ).1),hY,?_⟩
  rw [hl l,show l ∘ A = price c from funext fun σ => (hactual σ).2,hν]

#print axioms symmetric_lift_gap
end
end DoubleOrder
