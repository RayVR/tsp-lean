import HalfFactors
import HalfProjection

/-!
# Simple two-factors of a symmetric triple projection

All edge marginals hold in one convex decomposition.
The cost estimate for the mean applies to all symmetric metrics.
-/

namespace FractionalCuts
open Finset HalfCuts FactorGadget

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

theorem TripleWeights.edge_bound (hu : TripleWeights U) (hn : 4 ≤ Fintype.card V)
    (a b : V) : used U a b ≤ 2 / 3 := by
  by_cases h : a = b
  · subst b
    rw [hu.diagonal]
    norm_num
  have hc : ({a,b} : Finset V).card = 2 := by simp [h]
  have hn' := card_add_card_compl ({a,b} : Finset V)
  have hl := hu.cut_slack {a,b} ⟨hc.ge,by omega⟩
  rw [slack, TourMoments.cut_pair hu.feasible h] at hl
  linarith

theorem TripleWeights.two_factors (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    used U ∈ convexHull ℝ {y | TwoFactor y} :=
  (projected hu hn).two_factors hn

/-- One mixture of simple two-factors has the cost guarantee for all metrics. -/
theorem factor_projection {x : V → V → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ U, TripleWeights U ∧ JointFeasible 3 (used U) ∧ HalfCuts.Feasible (used U) ∧
      used U ∈ convexHull ℝ {y | TwoFactor y} ∧
      (4 ≤ Fintype.card V → ∀ a b, used U a b ≤ 2 / 3) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective c (used U) ≤ 4/3 * objective c x := by
  obtain ⟨U,hu,hc⟩ := triple_projection hx hn
  exact ⟨U,hu,hu.joint,projected hu hn,hu.two_factors hn,hu.edge_bound,hc⟩

#print axioms TripleWeights.two_factors
#print axioms factor_projection
end FractionalCuts
