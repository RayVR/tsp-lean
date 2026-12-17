import TwistPoint
import HalfStrength

/-!
# A strict gap between half cuts and thirds on a metric with distances one and two

The point satisfies all half-integral cuts, hence all domino parity
inequalities and all comb inequalities. A single cut with denominator
three gives the exact tour optimum on the same matrix.
-/

namespace TwistedPrism
open Finset FractionalCuts HalfCuts TSPRealTours
noncomputable section

theorem passes_half : HalfCuts.Feasible point :=
  HalfCuts.of_large feasible (by decide) cut_lower

theorem separation :
    (∀ a b, a ≠ b → cost a b = 1 ∨ cost a b = 2) ∧
    Denominator 2 point ∧ Domino.Feasible point ∧ CombFeasible 3 point ∧
    objective cost point = 179/9 ∧ ¬ Denominator 3 point ∧
    IsLeast {p : ℝ | ∃ x, SubtourFeasible x ∧ Denominator 3 x ∧ objective cost x = p} 20 ∧
    IsLeast {p : ℝ | ∃ x, FirstClosure x ∧ objective cost x = p} 20 ∧
    IsLeast {p : ℝ | ∃ r l, IsTour r l ∧ pathCost cost r l r = p} 20 := by
  have hd := passes_half.domino (by decide)
  refine ⟨?_,(rounded_iff feasible).mp passes_half,hd,hd.combs,point_cost,fails_thirds,
    exact_optima.2.2,exact_optima.2.1,exact_optima.1⟩
  intro a b hab
  rcases distance_range a b hab with h|h <;> norm_num [cost,h]

#print axioms separation
end
end TwistedPrism
