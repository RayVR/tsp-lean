import TurnCharge

/-!
# Metric slack of a shortcut residual

Each shortcut saves the triangle slack times the weight of the turn.
The total saving is zero if and only if each turn of positive weight is tight.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

/-- The shortcut residual removes one half of the weighted triangle slack. -/
theorem residual_slack (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a)
    (hT : ∀ v a b, T v a b = T v b a) :
    objective c x - objective c (residual x T) =
      1 / 2 * payment T (fun v a b ↦ c v a + c v b - c a b) := by
  have hu : (∑ a, ∑ b, c a b * used T b a) =
      ∑ a, ∑ b, c a b * used T a b := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [hc b a]
  have ha (v : V) : (∑ a, ∑ b, c v a * T v a b) =
      ∑ a, c v a * used T v a := by
    exact sum_congr rfl fun a _ ↦ by rw [used, mul_sum]
  have hb (v : V) : (∑ a, ∑ b, c v b * T v a b) =
      ∑ a, c v a * used T v a := by
    rw [sum_comm, ← ha v]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [hT v b a]
  have hj : (∑ v, ∑ a, ∑ b, c a b * T v a b) =
      ∑ a, ∑ b, c a b * joined T a b := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ by
      rw [sum_comm]
      exact sum_congr rfl fun b _ ↦ by rw [joined, mul_sum]
  unfold objective payment residual
  simp only [mul_sub, mul_add, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib, hu, ha, hb, hj]
  ring

/-- Metric triangle slack has nonnegative payment for nonnegative turns. -/
theorem payment_slack_nonneg (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hT : ∀ v a b, 0 ≤ T v a b) :
    0 ≤ payment T (fun v a b ↦ c v a + c v b - c a b) := by
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  apply mul_nonneg
  · have h := htri a v b
    rw [hc a v] at h
    change 0 ≤ c v a + c v b - c a b
    exact sub_nonneg.mpr h
  · exact hT v a b

/-- The total slack is zero if and only if each positive turn is tight. -/
theorem payment_slack_zero_iff (c : V → V → ℝ)
    (hc : ∀ a b, c a b = c b a)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hT : ∀ v a b, 0 ≤ T v a b) :
    payment T (fun v a b ↦ c v a + c v b - c a b) = 0 ↔
      ∀ v a b, 0 < T v a b → c v a + c v b = c a b := by
  have hslack (v a b : V) : 0 ≤ c v a + c v b - c a b := by
    have h := htri a v b
    rw [hc a v] at h
    exact sub_nonneg.mpr h
  constructor
  · intro hzero v a b hab
    have hv := (sum_eq_zero_iff_of_nonneg (fun v _ ↦
      sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦
        mul_nonneg (hslack v a b) (hT v a b))).mp hzero v (mem_univ v)
    have ha := (sum_eq_zero_iff_of_nonneg (fun a _ ↦
      sum_nonneg fun b _ ↦ mul_nonneg (hslack v a b) (hT v a b))).mp
        hv a (mem_univ a)
    have hb := (sum_eq_zero_iff_of_nonneg (fun b _ ↦
      mul_nonneg (hslack v a b) (hT v a b))).mp ha b (mem_univ b)
    have hz : c v a + c v b - c a b = 0 :=
      (mul_eq_zero.mp hb).resolve_right (ne_of_gt hab)
    linarith
  · intro htight
    apply sum_eq_zero
    intro v _
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    by_cases hab : T v a b = 0
    · simp [hab]
    have hpos : 0 < T v a b := lt_of_le_of_ne (hT v a b) (Ne.symm hab)
    change (c v a + c v b - c a b) * T v a b = 0
    rw [htight v a b hpos]
    ring

#print axioms residual_slack
#print axioms payment_slack_nonneg
#print axioms payment_slack_zero_iff

end
end FractionalCuts
