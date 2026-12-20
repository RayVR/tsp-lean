import CrossCount
import CrossMetric

/-!
# Edge prices on the two regions

The prices of the edges to the two new vertices are zero.
The other terms give the sum of the two regional costs.
-/

namespace RailJunction

open Finset RailBridge

private theorem edge_price (e : E) :
    price e = (if e ∈ triSet then 5 else 0) + (if e ∈ railSet 0 then 1 else 0) +
      (if e ∈ railSet 1 then 1 else 0) := by
  revert e
  decide +kernel

private theorem price_sum (T : Finset E) :
    ∑ e ∈ T, price e = 5 * (T ∩ triSet).card +
      (T ∩ railSet 0).card + (T ∩ railSet 1).card := by
  simp_rw [edge_price, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const,
    smul_eq_mul, mul_one, mul_comm _ 5]

private theorem total_price (T S : Finset E) :
    total T S = (∑ e ∈ T, price e) + 2 * ∑ e ∈ S, price e := by
  rw [price_sum, price_sum]
  unfold total count
  omega

private theorem split_prices (T : Finset Link) :
    ∑ e ∈ T, linkPrice e = ∑ b, ∑ e ∈ region T b, price e := by
  letI : DecidableEq Link := inferInstance
  rw [← univ_inter T, ← filter_mem_eq_inter, sum_filter, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [region, linkPrice, liftE, sum_filter]

theorem paid_pair {A B S : Finset Link} (ha : Cover A) (hb : Cover B)
    (hc : Connected cross (symmDiff A B ∪ S)) :
    118 ≤ (∑ e ∈ symmDiff A B, linkPrice e) + 2 * ∑ e ∈ S, linkPrice e := by
  rw [split_prices, split_prices, mul_sum, ← sum_add_distrib]
  simpa only [total_price] using cross_count ha hb hc

theorem sum_prices : (∑ e, linkPrice e) = 176 := by
  rw [split_prices]
  have hu (b : Bool) : region univ b = univ := by ext; simp
  simp only [hu, Fintype.sum_bool]
  decide +kernel

#print axioms paid_pair
#print axioms sum_prices

end RailJunction
