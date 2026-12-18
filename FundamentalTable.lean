import FractionalCuts

/-!
# Three matching tables

Three fixed-point-free involutions give one degree-two fractional table.
-/

namespace FundamentalMatch

open Finset FractionalCuts
open scoped BigOperators

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The weighted union of three perfect matchings. -/
def table (M H L : W → W) (a : ℝ) (p q : W) : ℝ :=
  (if q = M p then 1 else 0) +
    (if q = H p then 1 - a else 0) +
    (if q = L p then a else 0)

omit [Fintype W] in
theorem table_symm {M H L : W → W}
    (hM : Function.Involutive M) (hH : Function.Involutive H)
    (hL : Function.Involutive L) (a : ℝ) (p q : W) :
    table M H L a p q = table M H L a q p := by
  have hMeq : q = M p ↔ p = M q := by
    constructor <;> intro h
    · rw [h, hM]
    · rw [h, hM]
  have hHeq : q = H p ↔ p = H q := by
    constructor <;> intro h
    · rw [h, hH]
    · rw [h, hH]
  have hLeq : q = L p ↔ p = L q := by
    constructor <;> intro h
    · rw [h, hL]
    · rw [h, hL]
  unfold table
  rw [if_congr hMeq rfl rfl, if_congr hHeq rfl rfl, if_congr hLeq rfl rfl]

omit [Fintype W] in
theorem table_diag {M H L : W → W} (a : ℝ)
    (hM : ∀ p, M p ≠ p) (hH : ∀ p, H p ≠ p) (hL : ∀ p, L p ≠ p) (p : W) :
    table M H L a p p = 0 := by
  simp [table, Ne.symm (hM p), Ne.symm (hH p), Ne.symm (hL p)]

omit [Fintype W] in
theorem table_nonneg {M H L : W → W} {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (p q : W) : 0 ≤ table M H L a p q := by
  unfold table
  repeat' apply add_nonneg
  · split <;> norm_num
  · split
    · linarith
    · norm_num
  · split
    · exact ha.le
    · norm_num

theorem table_row_sum (M H L : W → W) (a : ℝ) (p : W) :
    ∑ q, table M H L a p q = 2 := by
  unfold table
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ (M p),
    Finset.sum_ite_eq' Finset.univ (H p),
    Finset.sum_ite_eq' Finset.univ (L p)]
  simp
  ring

omit [Fintype W] in
theorem table_M {M H L : W → W} (a : ℝ)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (p : W) :
    table M H L a p (M p) = 1 := by
  simp [table, hMH p, hML p]

omit [Fintype W] in
theorem table_H {M H L : W → W} (a : ℝ)
    (hMH : ∀ p, M p ≠ H p) (hHL : ∀ p, H p ≠ L p) (p : W) :
    table M H L a p (H p) = 1 - a := by
  simp [table, Ne.symm (hMH p), hHL p]

omit [Fintype W] in
theorem table_L {M H L : W → W} (a : ℝ)
    (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p) (p : W) :
    table M H L a p (L p) = a := by
  simp [table, Ne.symm (hML p), Ne.symm (hHL p)]

omit [Fintype W] in
theorem table_other {M H L : W → W} (a : ℝ) {p q : W}
    (hM : q ≠ M p) (hH : q ≠ H p) (hL : q ≠ L p) :
    table M H L a p q = 0 := by
  simp [table, hM, hH, hL]

/-- The objective is the weighted sum of the three matching costs. -/
theorem objective_table (M H L : W → W) (a : ℝ) (c : W → W → ℝ) :
    objective c (table M H L a) =
      ((∑ p, c p (M p)) + (1 - a) * (∑ p, c p (H p)) +
        a * (∑ p, c p (L p))) / 2 := by
  unfold objective table
  have hrow (p : W) :
      ∑ q, c p q *
          ((if q = M p then (1 : ℝ) else 0) +
            (if q = H p then 1 - a else 0) + if q = L p then a else 0) =
        c p (M p) + (1 - a) * c p (H p) + a * c p (L p) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (M p),
      Finset.sum_ite_eq' Finset.univ (H p),
      Finset.sum_ite_eq' Finset.univ (L p)]
    simp
    ring
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  ring

#print axioms table_symm
#print axioms table_diag
#print axioms table_nonneg
#print axioms table_row_sum
#print axioms objective_table

end

end FundamentalMatch
