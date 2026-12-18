import FactorMixture
import HalfStrength

/-!
# Simple two-factors from half-integral cuts

The half-integral cut inequalities imply the existence of a convex decomposition
into simple two-factors. The same mixture has a cost bound for each symmetric metric.
-/

namespace HalfCuts
open Finset FractionalCuts FactorGadget

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem Feasible.two_factors (hx : Feasible x) (hn : 3 ≤ Fintype.card V) :
    x ∈ convexHull ℝ {y | TwoFactor y} := by
  by_cases h4 : 4 ≤ Fintype.card V
  · exact twoFactor_mixture hx.1 (lift_point hx h4)
  apply subset_convexHull
  refine ⟨hx.1.symm,hx.1.diag_zero,hx.1.row_sum,?_⟩
  intro a b
  by_cases h : a = b
  · subst b
    exact Or.inl (hx.1.diag_zero _)
  right
  have hc : ({a,b} : Finset V).card = 2 := by simp [h]
  have hn' := card_add_card_compl ({a,b} : Finset V)
  obtain ⟨d,hd⟩ := card_eq_one.mp (by omega : ({a,b} : Finset V)ᶜ.card = 1)
  have he := cutWeight_compl hx.1.symm {a,b}
  rw [hd, TourMoments.cut_pair hx.1 h] at he
  have hdeg : cutWeight x {d} = 2 := hx.1.degree_two d
  linarith

theorem factor_metric (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ y, Feasible y ∧ y ∈ convexHull ℝ {z | TwoFactor z} ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective c y ≤ 10/9 * objective c x := by
  obtain ⟨y,hy,hc⟩ := metric hx hn
  exact ⟨y,hy,hy.two_factors hn,hc⟩

#print axioms Feasible.two_factors
#print axioms factor_metric
end HalfCuts
