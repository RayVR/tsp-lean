import JunctionPattern
import JunctionRail
import JunctionTriangles

/-!
# The price of a pair of perfect matchings

A triangle edge has price five. Each copy of a segment on a long path has price one.
The other edges have price zero. Use one copy of each edge of the symmetric difference
and two copies of each connector edge.
-/

namespace RailJunction

open Finset RailBridge

def total (T S : Finset E) : ℕ :=
  5 * count T S triSet + count T S (railSet 0) + count T S (railSet 1)

private theorem prices (x y : Pattern) :
    54 + 5 * (x.1.toNat + y.1.toNat) ≤
      5 * (if x.1 && y.1 then 10 else 8) +
      (if first x 0 = first y 0 then 12 else 7) +
      (if first x 1 = first y 1 then 12 else 7) := by
  revert x y
  decide

theorem pair_estimate {A B S : Finset E} (ha : Perfect A) (hb : Perfect B)
    (hc : Connected ends (symmDiff A B ∪ S)) :
    54 + 5 * (countSeg A (Sum.inl 0) + countSeg B (Sum.inl 0)) ≤
      total (symmDiff A B) S := by
  obtain ⟨x, hx⟩ := perfect_pattern ha
  obtain ⟨y, hy⟩ := perfect_pattern hb
  rw [hx.2.1, hy.2.1]
  exact (prices x y).trans (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 5 (triangle_count hx hy hc))
      (rail_count hx hy hc 0)) (rail_count hx hy hc 1))

/-- Only the sum of the two mean counts on one double edge is necessary. -/
theorem mean_price {J : Type} [Fintype J] (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hone : ∑ j, p j = 1)
    (A B S : J → Finset E) (ha : ∀ j, Perfect (A j)) (hb : ∀ j, Perfect (B j))
    (hc : ∀ j, Connected ends (symmDiff (A j) (B j) ∪ S j))
    (hu : ∑ j, p j * (↑(countSeg (A j) (Sum.inl 0)) + ↑(countSeg (B j) (Sum.inl 0))) = 1) :
    59 ≤ ∑ j, p j * total (symmDiff (A j) (B j)) (S j) := by
  calc
    59 = ∑ j, p j * (54 + 5 * ((countSeg (A j) (Sum.inl 0) : ℝ) +
          countSeg (B j) (Sum.inl 0))) := by
      simp_rw [mul_add (p _) (54 : ℝ), mul_left_comm (p _) (5 : ℝ), sum_add_distrib, ← sum_mul, ← mul_sum,
        hone, hu]
      norm_num
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast pair_estimate (ha j) (hb j) (hc j)) (hp j)

#print axioms pair_estimate
#print axioms mean_price

end RailJunction
