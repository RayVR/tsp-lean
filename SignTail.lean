import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
# Tail bound for sign sums

This file gives a Chernoff tail bound for the sum of `d` signs.
The proof uses two exponential terms, `Fintype.prod_sum`, and `Real.cosh_le_exp_half_sq`.
-/

namespace SparseEmbedding

/-- This theorem gives an upper bound on the number of sign strings with a large sum. -/
theorem sign_tail (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∑ w : Fin d → Bool, (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤
      (2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2)) := by
  have hsum : ∀ t : ℝ,
      ∑ w : Fin d → Bool, Real.exp (t * ∑ j : Fin d, (if w j then (1:ℝ) else -1)) =
        (2 * Real.cosh t) ^ d := by
    intro t
    calc
      ∑ w : Fin d → Bool, Real.exp (t * ∑ j : Fin d, (if w j then (1:ℝ) else -1))
          = ∑ w : Fin d → Bool, ∏ j : Fin d, Real.exp (t * (if w j then (1:ℝ) else -1)) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ _j : Fin d, ∑ b : Bool, Real.exp (t * (if b then (1:ℝ) else -1)) := by
              exact (Fintype.prod_sum fun (_ : Fin d) (b : Bool) =>
                Real.exp (t * (if b then (1:ℝ) else -1))).symm
      _ = ∏ _j : Fin d, (2 * Real.cosh t) := by
              refine Finset.prod_congr rfl fun _ _ => ?_
              rw [Fintype.sum_bool]
              simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, Real.cosh_eq]
              ring
      _ = (2 * Real.cosh t) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ w : Fin d → Bool,
      Real.exp (ε ^ 2 * d) *
          (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤
        Real.exp (ε * ∑ j : Fin d, (if w j then (1:ℝ) else -1)) +
          Real.exp (-ε * ∑ j : Fin d, (if w j then (1:ℝ) else -1)) := by
    intro w
    set s : ℝ := ∑ j : Fin d, (if w j then (1:ℝ) else -1)
    by_cases h : ε * d ≤ |s|
    · simp only [h, ↓reduceIte, mul_one]
      have hmul : ε ^ 2 * d ≤ ε * |s| := by
        calc
          ε ^ 2 * d = ε * (ε * d) := by ring
          _ ≤ ε * |s| := mul_le_mul_of_nonneg_left h he.le
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs] at hmul
        have h1 : Real.exp (ε ^ 2 * d) ≤ Real.exp (ε * s) := Real.exp_le_exp.mpr hmul
        linarith [Real.exp_pos (-ε * s)]
      · rw [abs_of_nonpos hs] at hmul
        have hmul' : ε ^ 2 * d ≤ -ε * s := by linarith
        have h1 : Real.exp (ε ^ 2 * d) ≤ Real.exp (-ε * s) := Real.exp_le_exp.mpr hmul'
        linarith [Real.exp_pos (ε * s)]
    · simp only [h, ↓reduceIte, mul_zero]
      positivity
  have hmain :
      Real.exp (ε ^ 2 * d) *
          ∑ w : Fin d → Bool,
            (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤
        (2:ℝ) ^ d * (2 * Real.exp (d * (ε ^ 2 / 2))) := by
    calc
      Real.exp (ε ^ 2 * d) *
          ∑ w : Fin d → Bool,
            (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0)
          = ∑ w : Fin d → Bool,
              Real.exp (ε ^ 2 * d) *
                (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) := by
              rw [Finset.mul_sum]
      _ ≤ ∑ w : Fin d → Bool,
            (Real.exp (ε * ∑ j : Fin d, (if w j then (1:ℝ) else -1)) +
              Real.exp (-ε * ∑ j : Fin d, (if w j then (1:ℝ) else -1))) := by
              exact Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ w : Fin d → Bool, Real.exp (ε * ∑ j : Fin d, (if w j then (1:ℝ) else -1))) +
            (∑ w : Fin d → Bool, Real.exp (-ε * ∑ j : Fin d, (if w j then (1:ℝ) else -1))) := by
              rw [Finset.sum_add_distrib]
      _ = (2 * Real.cosh ε) ^ d + (2 * Real.cosh (-ε)) ^ d := by
              rw [hsum ε, hsum (-ε)]
      _ = 2 * (2 * Real.cosh ε) ^ d := by
              rw [Real.cosh_neg]
              ring
      _ ≤ 2 * (2 * Real.exp (ε ^ 2 / 2)) ^ d := by
              have hcosh : 2 * Real.cosh ε ≤ 2 * Real.exp (ε ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq ε) (by norm_num)
              have hnonneg : 0 ≤ 2 * Real.cosh ε :=
                mul_nonneg (by norm_num) (Real.cosh_pos ε).le
              gcongr
      _ = (2:ℝ) ^ d * (2 * Real.exp (d * (ε ^ 2 / 2))) := by
              rw [mul_pow, ← Real.exp_nat_mul]
              ring
  have hdiv :
      ∑ w : Fin d → Bool, (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤
        Real.exp (-(ε ^ 2 * d)) * ((2:ℝ) ^ d * (2 * Real.exp (d * (ε ^ 2 / 2)))) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (Real.exp_pos (-(ε ^ 2 * d))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  calc
    ∑ w : Fin d → Bool, (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0)
        ≤ Real.exp (-(ε ^ 2 * d)) * ((2:ℝ) ^ d * (2 * Real.exp (d * (ε ^ 2 / 2)))) := hdiv
    _ = (2:ℝ) ^ d * (2 * (Real.exp (-(ε ^ 2 * d)) * Real.exp (d * (ε ^ 2 / 2)))) := by ring
    _ = (2:ℝ) ^ d * (2 * Real.exp (-(ε ^ 2 * d) + d * (ε ^ 2 / 2))) := by rw [← Real.exp_add]
    _ = (2:ℝ) ^ d * (2 * Real.exp (-(ε ^ 2 * d) / 2)) := by
          rw [show -(ε ^ 2 * (d : ℝ)) + (d : ℝ) * (ε ^ 2 / 2) = -(ε ^ 2 * (d : ℝ)) / 2 by ring]

#print axioms sign_tail

end SparseEmbedding
