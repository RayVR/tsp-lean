import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The price of odd passage through one square

Two adjacent ports face the left region and the other two face the right.
The cost of each incident path includes the arm at its other end.
A gap on this path needs a positive connection at the square.
-/

namespace RailBridge.Subdivision
open Finset

private theorem one_arm {L s n : ℕ}
    (h : if s % 2 = 1 then L + 1 ≤ n else 2*L + 2 ≤ n ∨ (2*L ≤ n ∧ 2 ≤ s)) :
    (if s % 2 = 1 then 2*L+3 else 4*L+2) ≤ 2*n+s := by
  split_ifs at h ⊢ <;> omega

private theorem one_end {I J a b d x y : ℕ} (ho : (b + d) % 2 = 1)
    (hx : if (a+d) % 2 = 1 then I+1 ≤ x else 2*I+2 ≤ x ∨ (2*I ≤ x ∧ 2 ≤ a+d))
    (hy : if (a+b) % 2 = 1 then J+1 ≤ y else 2*J+2 ≤ y ∨ (2*J ≤ y ∧ 2 ≤ a+b)) :
    let n := (if (a+d) % 2 = 1 then 2*I+3 else 4*I+2) +
      (if (a+b) % 2 = 1 then 2*J+3 else 4*J+2)
    n ≤ 2*(x+y)+3 ∧ (b+d = 1 → n+1 ≤ 2*(x+y+2*a)) := by
  dsimp only
  split_ifs at hx hy ⊢ <;> omega

/-- The sides in cyclic order have counts a,b,c,d. Ports 1 and 2 share a.
The four path bills are x,y,z,w. When a and c vanish, the two even paths
at a cross side cannot each have a gap away from the square.
The inequality uses twice the price to give integral coefficients. -/
theorem adjacent_square_weighted_price {I J K L a b c d x y z w : ℕ}
    (hx : if (a+d) % 2 = 1 then I+1 ≤ x else 2*I+2 ≤ x ∨ (2*I ≤ x ∧ 2 ≤ a+d))
    (hy : if (a+b) % 2 = 1 then J+1 ≤ y else 2*J+2 ≤ y ∨ (2*J ≤ y ∧ 2 ≤ a+b))
    (hz : if (c+b) % 2 = 1 then K+1 ≤ z else 2*K+2 ≤ z ∨ (2*K ≤ z ∧ 2 ≤ c+b))
    (hw : if (c+d) % 2 = 1 then L+1 ≤ w else 2*L+2 ≤ w ∨ (2*L ≤ w ∧ 2 ≤ c+d))
    (hb : a+c = 0 → b % 2 = 0 → 2*J+2 ≤ y ∨ 2*K+2 ≤ z)
    (hd : a+c = 0 → d % 2 = 0 → 2*L+2 ≤ w ∨ 2*I+2 ≤ x) :
    (if (a+d) % 2 = 1 then 2*I+3 else 4*I+2) +
    (if (a+b) % 2 = 1 then 2*J+3 else 4*J+2) +
    (if (c+b) % 2 = 1 then 2*K+3 else 4*K+2) +
    (if (c+d) % 2 = 1 then 2*L+3 else 4*L+2) +
    (if (b+d) % 2 = 1 then 4 else 0) ≤ 2 * (x+y+z+w+2*(a+c)+b+d) := by
  by_cases h : (b+d) % 2 = 1
  · rw [if_pos h]
    have h₁ := one_end h hx hy
    have h₂ := one_end h hw hz
    by_cases hy1 : b+d = 1
    · have := h₁.2 hy1
      have := h₂.2 hy1
      omega
    by_cases ha : a+c = 0
    · have h0 : a = 0 := by omega
      have h0' : c = 0 := by omega
      simp only [h0,h0',zero_add] at hx hy hz hw ⊢
      by_cases hodd : b % 2 = 1
      · have he : d % 2 ≠ 1 := by omega
        simp only [hodd,he,if_true,if_false] at hx hy hz hw ⊢
        have := hd ha (by omega)
        omega
      · have he : d % 2 = 1 := by omega
        simp only [hodd,he,if_true,if_false] at hx hy hz hw ⊢
        have := hb ha (by omega)
        omega
    · omega
  · rw [if_neg h]
    have h₁ := one_arm hx
    have h₂ := one_arm hy
    have h₃ := one_arm hz
    have h₄ := one_arm hw
    omega

#print axioms adjacent_square_weighted_price

private theorem uniform_end (a b d : ℕ) {L : ℕ} (hL : 0 < L) :
    4*L + 6 + (if (b+d) % 2 = 1 then 2*L-1 else 0) ≤
      (if (a+d) % 2 = 1 then 2*L+3 else 4*L+2) +
      (if (a+b) % 2 = 1 then 2*L+3 else 4*L+2) := by
  split_ifs <;> omega

/-- The price in one row for four equal lengths. -/
theorem adjacent_square_price {L a b c d x y z w : ℕ} (hL : 0 < L)
    (hx : if (a+d) % 2 = 1 then L + 1 ≤ x else 2*L + 2 ≤ x ∨ (2*L ≤ x ∧ 2 ≤ a+d))
    (hy : if (a+b) % 2 = 1 then L + 1 ≤ y else 2*L + 2 ≤ y ∨ (2*L ≤ y ∧ 2 ≤ a+b))
    (hz : if (c+b) % 2 = 1 then L + 1 ≤ z else 2*L + 2 ≤ z ∨ (2*L ≤ z ∧ 2 ≤ c+b))
    (hw : if (c+d) % 2 = 1 then L + 1 ≤ w else 2*L + 2 ≤ w ∨ (2*L ≤ w ∧ 2 ≤ c+d))
    (hb : a+c = 0 → b % 2 = 0 → 2*L + 2 ≤ y ∨ 2*L + 2 ≤ z)
    (hd : a+c = 0 → d % 2 = 0 → 2*L + 2 ≤ w ∨ 2*L + 2 ≤ x) :
    4*L + 6 + (if (b+d) % 2 = 1 then 2*L + 1 else 0) ≤
      x+y+z+w+2*(a+c)+b+d := by
  have hwgt := adjacent_square_weighted_price hx hy hz hw hb hd
  have h₁ := uniform_end a b d hL
  have h₂ := uniform_end c b d hL
  by_cases h : (b+d) % 2 = 1
  · rw [if_pos h] at h₁ h₂ hwgt ⊢
    omega
  · rw [if_neg h] at h₁ h₂ hwgt ⊢
    omega

#print axioms adjacent_square_price

/-- The mean bounds on the four paths and the two pairs of sides imply
the sharp limit on odd passage through an adjacent pair of ports. -/
theorem adjacent_square_bound {J : Type} [Fintype J] (μ : J → ℝ) (hm : ∀ j, 0 ≤ μ j)
    (hs : ∑ j, μ j = 1) {L : ℕ} (hL : 0 < L) (a b c d x y z w : J → ℕ)
    (hx : ∀ i, if (a i+d i) % 2 = 1 then L+1 ≤ x i else
      2*L+2 ≤ x i ∨ (2*L ≤ x i ∧ 2 ≤ a i+d i))
    (hy : ∀ i, if (a i+b i) % 2 = 1 then L+1 ≤ y i else
      2*L+2 ≤ y i ∨ (2*L ≤ y i ∧ 2 ≤ a i+b i))
    (hz : ∀ i, if (c i+b i) % 2 = 1 then L+1 ≤ z i else
      2*L+2 ≤ z i ∨ (2*L ≤ z i ∧ 2 ≤ c i+b i))
    (hw : ∀ i, if (c i+d i) % 2 = 1 then L+1 ≤ w i else
      2*L+2 ≤ w i ∨ (2*L ≤ w i ∧ 2 ≤ c i+d i))
    (hb : ∀ i, a i+c i = 0 → b i % 2 = 0 → 2*L+2 ≤ y i ∨ 2*L+2 ≤ z i)
    (hd : ∀ i, a i+c i = 0 → d i % 2 = 0 → 2*L+2 ≤ w i ∨ 2*L+2 ≤ x i)
    (hstep : 3 * ∑ i, μ i * (x i + y i + z i + w i) ≤ 16 * (L + 1 : ℝ))
    (hnear : 3 * ∑ i, μ i * (a i + c i) ≤ 4)
    (hfar : 3 * ∑ i, μ i * (b i + d i) ≤ 4) :
    3 * (2*L + 1 : ℝ) * (∑ i, if (b i + d i) % 2 = 1 then μ i else 0) ≤
      4*L + 10 := by
  have h (i) : (4 * L + 6 : ℝ) * μ i +
      (2 * L + 1 : ℝ) * (if (b i + d i) % 2 = 1 then μ i else 0) ≤
      μ i * (x i + y i + z i + w i) + 2 * (μ i * (a i + c i)) +
        μ i * (b i + d i) := by
    have hp := adjacent_square_price hL (hx i) (hy i) (hz i) (hw i) (hb i) (hd i)
    have ht := Nat.cast_le (α := ℝ) |>.mpr hp
    push_cast at ht
    split_ifs at ht ⊢ <;> linarith only [mul_le_mul_of_nonneg_left ht (hm i)]
  have hall := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,hs, ← mul_sum,← mul_sum] at hall
  linarith only [hall,hstep,hnear,hfar]

#print axioms adjacent_square_bound

end RailBridge.Subdivision
