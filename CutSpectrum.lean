import CutBonus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Change of a determinant in four dimensions

Use one eigenbasis for the odd crossing event and the event that all four
edges occur. The rank one calculation does not require an inverse.
-/

namespace CutLaw

open Matrix Finset

theorem det_drop (d x : Fin 4 → ℝ) :
    (diagonal d).det - (diagonal d - vecMulVec x x).det =
        (x 0)^2 * (d 1*d 2*d 3) + (x 1)^2 * (d 0*d 2*d 3) +
        (x 2)^2 * (d 0*d 1*d 3) + (x 3)^2 * (d 0*d 1*d 2) := by
  rw [det_diagonal,Fin.prod_univ_four,det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three,submatrix_apply,Matrix.sub_apply,vecMulVec_apply,
    diagonal_apply,Fin.zero_succAbove]
  simp +decide [show (1 : Fin 4).succAbove = ![0,2,3] by ext i; fin_cases i <;> rfl,
    show (2 : Fin 4).succAbove = ![0,1,3] by ext i; fin_cases i <;> rfl,
    show (3 : Fin 4).succAbove = ![0,1,2] by ext i; fin_cases i <;> rfl,
    show (Fin.succ 2 : Fin 4) = 3 by rfl, show (2 : Fin 4).val = 2 by rfl,
    show (3 : Fin 4).val = 3 by rfl, Matrix.cons_val]
  ring

theorem interior_drop {a b c s x y z w : ℝ}
    (hab : 0 ≤ coeff s a b) (hac : 0 ≤ coeff s a c) (hbc : 0 ≤ coeff s b c)
    (ha : 0 ≤ 1-a^2) (hb : 0 ≤ 1-b^2) (hc : 0 ≤ 1-c^2)
    (hz : x^2 + y^2*a + z^2*b + w^2*c = 0) (hu : x^2 + y^2 + z^2 + w^2 = 1) :
    s*(1+a)*(1+b)*(1+c)/4 ≤
      x^2 * (a*b*c) + y^2 * (b*c) + z^2 * (a*c) + w^2 * (a*b) := by
  have hk := add_nonneg (add_nonneg
    (mul_nonneg (sq_nonneg y) (mul_nonneg ha hbc))
    (mul_nonneg (sq_nonneg z) (mul_nonneg hb hac)))
    (mul_nonneg (sq_nonneg w) (mul_nonneg hc hab))
  unfold coeff at hk
  have hs : y^2*(1-a) + z^2*(1-b) + w^2*(1-c) = 1 := by linarith only [hz,hu]
  linarith only [hk,congrArg (fun t : ℝ => t*a*b*c) hz,
    congrArg (fun t : ℝ => t*s*(1+a)*(1+b)*(1+c)) hs]

variable {E : Type} [Fintype E]

/-- A bound on all subset sums also bounds the sum of the positive terms. -/
theorem column_budget (A B C v : E → ℝ) (a b c : ℝ)
    (hv : ∀ e, 4*v e ≤ A e * max a 0 + B e * max b 0 + C e * max c 0)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) (hC : ∀ e, 0 ≤ C e)
    (S : Finset E) :
    4 * (∑ e ∈ S, v e) ≤
      (∑ e, A e) * max a 0 + (∑ e, B e) * max b 0 + (∑ e, C e) * max c 0 := by
  simp only [sum_mul,← sum_add_distrib]
  rw [mul_sum]
  refine (sum_le_sum fun e _ => hv e).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun e _ _ =>
    add_nonneg (add_nonneg (mul_nonneg (hA e) (le_max_right _ _))
      (mul_nonneg (hB e) (le_max_right _ _))) (mul_nonneg (hC e) (le_max_right _ _))

end CutLaw
