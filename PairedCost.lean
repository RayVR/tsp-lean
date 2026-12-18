import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A bound from two connection costs

The coefficients depend on the two partition ratios.
The proof gives the larger coefficient to the factor with the larger ratio.
-/

namespace RailBridge

theorem paired_cost (m a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 4 * u ≤ 1) (hv : 4 * v ≤ 1)
    (hpair : 1 ≤ (2 - 6 * u) * (2 - 6 * v))
    (hm₁ : m ≤ a + 2 * u * b) (hm₂ : m ≤ b + 2 * v * a) :
    m ≤ 2 / 3 * (a + b) := by
  have hx : 0 ≤ 1 - 2 * v := by linarith
  have hy : 0 ≤ 1 - 2 * u := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hm₁ hx
  have h₂ := mul_le_mul_of_nonneg_left hm₂ hy
  have hfactor : 1 - 4 * u * v ≤ (2 / 3 : ℝ) * (2 - 2 * u - 2 * v) := by
    linarith only [hpair]
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hpositive : 0 < 2 - 2 * u - 2 * v := by linarith
  apply (mul_le_mul_left hpositive).mp
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hfactor hab]

theorem paired_quarter (u v : ℝ) (hu : 4 * u ≤ 1) (hv : 4 * v ≤ 1)
    (h : u = 0 ∨ v = 0) :
    1 ≤ (2 - 6 * u) * (2 - 6 * v) := by
  rcases h with rfl | rfl <;> norm_num <;> linarith

#print axioms RailBridge.paired_cost
#print axioms RailBridge.paired_quarter

end RailBridge
