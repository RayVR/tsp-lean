import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cap completion cost

Two cost estimates combine to bound a cyclic rail completion.
-/

namespace RailBridge

/-- The cap factor is at most one third. -/
theorem cap_factor_le_third {k : ℝ} (hk : 3 ≤ k) :
    max (1 / k) (k / (3 * k + 2)) ≤ 1 / 3 := by
  have hkpos : 0 < k := by linarith
  apply max_le
  · apply (div_le_iff₀ hkpos).2
    norm_num
    linarith
  · apply (div_le_iff₀ (by linarith : 0 < 3 * k + 2)).2
    norm_num
    linarith

/-- The cap factor is less than one third above three rails. -/
theorem cap_factor_lt_third {k : ℝ} (hk : 3 < k) :
    max (1 / k) (k / (3 * k + 2)) < 1 / 3 := by
  have hkpos : 0 < k := by linarith
  rw [max_lt_iff]
  constructor
  · apply (div_lt_iff₀ hkpos).2
    norm_num
    linarith
  · apply (div_lt_iff₀ (by linarith : 0 < 3 * k + 2)).2
    norm_num
    linarith

/-- The two estimates on walks give the bound on the tour. -/
theorem cap_cost_bound {k n R C D F m : ℝ}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hnk : 2 * n ≤ k + 1)
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hDR : k * D ≤ R) (hFC : 2 * n * F ≤ (n - 1) * C)
    (hm₁ : 4 * m ≤ 4 * (R + D) + 2 * C + 2 * F)
    (hm₂ : m ≤ 2 * R + C / 2) :
    m ≤ (1 + max (1 / k) (k / (3 * k + 2))) * (R + C / 2) := by
  have hkpos : 0 < k := by linarith
  have hkplus : 0 < k + 1 := by positivity
  have hfee : 2 * (k + 1) * F ≤ (k - 1) * C := by
    apply le_of_mul_le_mul_left _ (show 0 < n by linarith)
    linarith only [mul_le_mul_of_nonneg_left hFC hkplus.le,
      mul_le_mul_of_nonneg_right hnk hC]
  by_cases hs : k ^ 2 ≤ 3 * k + 2
  · have hsmall : k * F ≤ C := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * (k + 1) by positivity)
      linarith only [mul_le_mul_of_nonneg_left hfee hkpos.le,
        mul_le_mul_of_nonneg_right hs hC]
    suffices m ≤ (1 + 1 / k) * (R + C / 2) by
      refine this.trans ?_
      gcongr
      exact le_max_left _ _
    field_simp
    apply (le_div_iff₀ (by positivity)).2
    linarith only [mul_le_mul_of_nonneg_left hm₁ hkpos.le, hDR, hsmall]
  · have hlarge : 0 ≤ k ^ 2 - 3 * k - 2 := by linarith
    suffices m ≤ (1 + k / (3 * k + 2)) * (R + C / 2) by
      refine this.trans ?_
      gcongr
      exact le_max_right _ _
    apply le_of_mul_le_mul_left _ (show 0 < k - 1 by linarith)
    field_simp
    apply (le_div_iff₀ (by positivity)).2
    linarith only [mul_le_mul_of_nonneg_left hm₁ (mul_pos hkpos hkplus).le,
      mul_le_mul_of_nonneg_left hm₂ hlarge, mul_le_mul_of_nonneg_left hDR hkplus.le,
      mul_le_mul_of_nonneg_left hfee hkpos.le]

#print axioms cap_factor_le_third
#print axioms cap_factor_lt_third
#print axioms cap_cost_bound

end RailBridge
