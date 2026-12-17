import TurnWeights

/-!
# Cost and row sums for shortcuts

For a symmetric cost function that obeys the triangle inequality, `objective c (joined T)` is not more than two times `objective c x`.
Each row sum of `joined T` is equal to `2`.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

omit [DecidableEq V] in
/-- For a symmetric cost function that obeys the triangle inequality, `objective c (joined T)` is not more than two times `objective c x`. -/
theorem shortcut_cost
    (hn : ∀ v a b, 0 ≤ T v a b)
    (hs : ∀ v a b, T v a b = T v b a)
    (hu : ∀ v a, used T v a = x v a)
    (c : V → V → ℝ) (cs : ∀ a b, c a b = c b a) (ct : ∀ a b d, c a d ≤ c a b + c b d) :
    objective c (joined T) ≤ 2 * objective c x := by
  have hj : (∑ v, ∑ a, ∑ b, c a b * T v a b) = ∑ a, ∑ b, c a b * joined T a b := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [sum_comm]; simp only [joined, mul_sum]
  have hle : (∑ v, ∑ a, ∑ b, c a b * T v a b) ≤
      ∑ v, ∑ a, ∑ b, (c v a * T v a b + c v b * T v a b) := by
    refine sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have htri : c a b ≤ c v a + c v b := by
      rw [cs v a]
      exact ct a v b
    calc
      c a b * T v a b ≤ (c v a + c v b) * T v a b := mul_le_mul_of_nonneg_right htri (hn v a b)
      _ = c v a * T v a b + c v b * T v a b := add_mul _ _ _
  have ha (v : V) : (∑ a, ∑ b, c v a * T v a b) = ∑ a, c v a * x v a := by
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, ← used, hu v a]
  have hb (v : V) : (∑ a, ∑ b, c v b * T v a b) = ∑ b, c v b * x v b := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← hu v b, used, mul_sum]
    exact sum_congr rfl fun a _ => by rw [hs v a b]
  simp only [sum_add_distrib, ha, hb] at hle
  unfold objective
  rw [← hj]
  linarith

/-- Each row sum of `joined T` is equal to `2`. -/
theorem shortcut_rows
    (hx : SubtourFeasible x)
    (hu : ∀ v a, used T v a = x v a)
    (a : V) :
    (∑ b, joined T a b) = 2 := by
  calc
    ∑ b, joined T a b = ∑ v, used T v a := by
      simp only [joined, used]
      exact sum_comm
    _ = ∑ v, x a v := sum_congr rfl fun v _ => by rw [hu v a, hx.symm v a]
    _ = 2 := hx.row_sum a

#print axioms shortcut_cost
#print axioms shortcut_rows

end
end FractionalCuts
