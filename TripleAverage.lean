import TreeLeaves

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] {U : V → V → V → ℝ}

/-- Each side of a triangle gives the same sum for all orders together. -/
theorem TripleWeights.triangle_payment (hu : TripleWeights U) (A : V → V → ℝ) :
    (∑ a, ∑ b, ∑ c, (A a b + A a c + A b c) * U a b c) =
      6 * objective A (used U) := by
  unfold objective used
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : (∑ a, ∑ b, ∑ c, A a c * U a b c) =
      ∑ a, ∑ b, ∑ c, A a b * U a b c := by
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [hu.arms]
  have h3 : (∑ a, ∑ b, ∑ c, A b c * U a b c) =
      ∑ a, ∑ b, ∑ c, A a b * U a b c := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [hu.centers, hu.arms, hu.centers, hu.arms]
  rw [h2, h3]
  simp_rw [← Finset.mul_sum]
  ring

theorem TripleWeights.triple_average [DecidableEq V] (hu : TripleWeights U)
    (r : V → ℕ) (A : V → V → ℝ)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      2 * ((r a : ℝ) + r b + r c) ≤ A a b + A a c + A b c) :
    2 * ∑ v, (r v : ℝ) ≤ objective A (used U) := by
  rw [← HalfCuts.objective_ends hu.feasible]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
  rw [← hu.triangle_payment,← hu.triangle_payment]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  by_cases hab : a = b
  · subst b
    rw [hu.arms a a c,hu.centers a c a,hu.diag,mul_zero,mul_zero]
  by_cases hac : a = c
  · subst c
    rw [hu.centers a b a,hu.diag,mul_zero,mul_zero]
  by_cases hbc : b = c
  · subst c
    rw [hu.diag,mul_zero,mul_zero]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [h a b c hab hac hbc]) (hu.nonneg _ _ _)

#print axioms TripleWeights.triangle_payment
#print axioms TripleWeights.triple_average
end
end FractionalCuts
