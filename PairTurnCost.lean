import PairTurns
import ResidualSlack

/-!
# The cost of an oriented projection

Only the triangle inequalities on the chosen arms are necessary.
-/

namespace FundamentalMatch
open Finset FractionalCuts CutObjectives
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M : W → W} {A : Matrix W W ℝ}

/-- The four-thirds bound has an exact slack on each directed edge. -/
theorem pairTurns_slack (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W)
    (c : W → W → ℝ) (hc : ∀ i j, c i j = c j i) :
    4 * objective c (pairPoint M A) - 3 * objective c (used (symmetrizeTurns (pairTurns M A))) =
      ∑ v, ∑ j, (c v (M v) + c v j - c (M v) j) * A v j := by
  let T := fun v i j => pairTurns M A v i j / 3
  have he := residual_slack (x := fun i j => 4/3 * pairPoint M A i j) (T := T) c hc
    (fun v i j => congrArg (· / 3) (pairTurns_symm M A v i j))
  unfold T at he
  rw [pairTurns_residual hM hA,objective_comm c (fun i j => _),objective_mul,
    objective_comm _ c] at he
  let d := fun v i j => c v i + c v j - c i j
  have hd (v i j) : d v i j = d v j i := by unfold d; rw [hc i j, add_comm]
  have hr (v : W) : (∑ i, ∑ j, d v i j * (pairTurns M A v i j / 3)) =
      2/3 * ∑ j, d v (M v) j * A v j := by
    simp only [pairTurns, add_div, mul_add, sum_add_distrib]
    rw [sum_comm (f := fun i j => d v i j * ((if j = M v then A v i else 0) / 3))]
    simp only [← mul_div_assoc, ← sum_div, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
      sum_ite_eq', mem_univ, if_true]
    simp only [fun i => hd v i (M v)]
    ring
  have hpay : payment T d = 2/3 * ∑ v, ∑ j, d v (M v) j * A v j := by
    simp only [payment,T,hr,← mul_sum]
  unfold d T at hpay
  linarith

/-- A nonnegative price on each chosen turn suffices for the bound. -/
theorem pairTurns_cost (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W)
    (c : W → W → ℝ) (hc : ∀ i j, c i j = c j i)
    (ht : ∀ v j, 0 < A v j → c (M v) j ≤ c v (M v) + c v j) :
    objective c (used (symmetrizeTurns (pairTurns M A))) ≤ 4/3 * objective c (pairPoint M A) := by
  have he := pairTurns_slack hM hA c hc
  have h : 0 ≤ 4 * objective c (pairPoint M A) -
      3 * objective c (used (symmetrizeTurns (pairTurns M A))) := by
    rw [he]
    apply sum_nonneg
    intro v _
    apply sum_nonneg
    intro j _
    rcases (hA.1 v j).eq_or_lt with h|h
    · rw [← h,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (ht v j h)) h.le
  linarith

#print axioms pairTurns_slack
#print axioms pairTurns_cost

end
end FundamentalMatch
