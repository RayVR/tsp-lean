import ShiftPositive

/-!
# Counts with a fixed mass equation

The total number of selected variables is fixed. Each partial count is between zero and this total.
The two inequalities remain valid after a square test and after a shift of the moment function.
-/

namespace DirectedGap
open Finset Localizing

variable {E : Type} [DecidableEq E]

/-- A sum of positive shifts is positive. The unshifted function need not be positive. -/
theorem psd_count_of_shifts {r : ℕ} {a : ℝ} (ha : 0 ≤ a) {y : Finset E → ℝ}
    {T : Finset E} (hs : ∀ e ∈ T, PSD r fun U => y (insert e U)) :
    PSD r (countOp T a y) := by
  intro I _ U w hU
  simp only [countOp_apply,mul_left_comm (w _ * w _) a,← mul_sum]
  refine mul_nonneg ha ?_
  simp only [mul_sum]
  have h := sum_nonneg (s := T) fun e he => hs e he I U w hU
  rw [sum_comm] at h
  simpa only [sum_comm (s := T) (t := univ)] using h

variable [Fintype E] {n : ℝ} {r d : ℕ} {y : Finset E → ℝ}

/-- The sum of all one-variable shifts equals a fixed multiple of each moment. -/
def FixedMass (d : ℕ) (n : ℝ) (y : Finset E → ℝ) : Prop :=
  ∀ U, U.card ≤ d → (∑ e, y (insert e U)) = n * y U

theorem FixedMass.condition (hy : FixedMass d n y) (S : Finset E) (hd : r + S.card ≤ d) :
    FixedMass r n (fun U => y (S ∪ U)) := by
  intro U hU
  simp only [union_insert]
  exact hy _ ((card_union_le _ _).trans (by omega))

theorem FixedMass.add_smul {x : Finset E → ℝ} (hy : FixedMass d n y)
    (hx : FixedMass d n x) (a : ℝ) : FixedMass d n (y + a • x) := by
  intro U hU
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hy U hU, hx U hU]
  ring

theorem FixedMass.residual (hy : FixedMass (d+1) n y) (b : ℝ) (T : Finset E) (c : E → ℝ) :
    FixedMass d n (linearResidual y b T c) := by
  intro U hU
  have hs (e : E) : (∑ f, y (insert e (insert f U))) = n * y (insert e U) := by
    simp_rw [insert_comm e _ U]
    exact hy _ ((card_insert_le _ _).trans (by omega))
  unfold linearResidual
  rw [sum_add_distrib, ← mul_sum, hy U (by omega), sum_comm]
  simp only [← mul_sum, hs, mul_add]
  congr 1
  · ring
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem FixedMass.count (hy : FixedMass (d+1) n y) (T : Finset E) (a : ℝ) :
    FixedMass d n (countOp T a y) := by
  have he : countOp T a y = linearResidual y 0 T (fun _ => a) := by
    funext U
    simp [countOp_apply,linearResidual,mul_sum]
  rw [he]
  exact hy.residual _ _ _

theorem psd_count_complement (T : Finset E) (hn : 0 < n) (hy : PSD (r+1) y)
    (hm : FixedMass (2*r) n y) : PSD r (y - countOp T n⁻¹ y) := by
  have hc : PSD r (countOp (univ \ T) n⁻¹ y) :=
    psd_count_of_shifts (inv_nonneg.mpr hn.le) fun e _ => psd_insert hy e
  intro I _ U w hU
  have he (i j : I) : (y - countOp T n⁻¹ y) (U i ∪ U j) =
      countOp (univ \ T) n⁻¹ y (U i ∪ U j) := by
    have hmass := hm (U i ∪ U j) ((card_union_le _ _).trans (by
      have := hU i
      have := hU j
      omega))
    rw [Pi.sub_apply,countOp_apply,countOp_apply,sub_eq_iff_eq_add,
      ← mul_add,sum_sdiff (subset_univ T),hmass,inv_mul_cancel_left₀ hn.ne']
  simp_rw [he]
  exact hc I U w hU

#print axioms psd_count_of_shifts
#print axioms FixedMass.residual
#print axioms psd_count_complement

end DirectedGap
