import MetricDetours

/-!
# A lower bound for specified arm weights

A price on each arm gives a lower bound on the total cost of shortcuts.
The prices at the two arms must sum to at most the triangle slack.
-/

namespace FractionalCuts
open Finset TourHull CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A tour cost bound and prices on the two arms constrain the initial cost.
The edge costs can be negative. -/
theorem arm_price_bound {X : V → V → ℝ} {T : V → V → V → ℝ} {r : V}
    (hn : ∀ v a b, 0 ≤ T v a b) (hs : ∀ v a b, T v a b = T v b a)
    (hy : residual X T ∈ convexHull ℝ (points r))
    (c p : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (hp : ∀ v a b, 0 < T v a b → p v a + p v b ≤ c v a + c v b - c a b)
    (m : ℝ) (hm : ∀ z ∈ points r, m ≤ objective c z) :
    m + (∑ v, ∑ a, p v a * used T v a) ≤ objective c X := by
  obtain ⟨z, hz, he⟩ := minimum_of_mixture hy c
  have hcost := (hm z hz).trans he
  have hle : payment T (fun v a b => p v a + p v b) ≤
      payment T (fun v a b => c v a + c v b - c a b) := by
    refine sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rcases (hn v a b).eq_or_lt with ht | ht
    · rw [← ht, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (hp v a b ht) ht.le
  have hsum (v : V) : (∑ a, ∑ b, (p v a + p v b) * T v a b) =
      2 * ∑ a, p v a * used T v a := by
    rw [two_mul]
    simp only [add_mul, sum_add_distrib, used, mul_sum]
    rw [sum_comm (f := fun a b => p v b * T v a b)]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs v b a]
  have heq : payment T (fun v a b => p v a + p v b) =
      2 * (∑ v, ∑ a, p v a * used T v a) := by
    rw [payment, mul_sum]
    exact sum_congr rfl fun v _ => hsum v
  linarith only [hcost, hle, heq, residual_slack (x := X) c hc hs]

#print axioms arm_price_bound

end
end FractionalCuts
