import SquareSwitch.Count

/-!
# Four spare edges

The rank is one less than the component count in a disconnected row.
A pointwise bound transfers this difference to the mean.
Use a second bound if both fixed rows have rank zero.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

theorem trim {I : Type} [Fintype I] (r : I → ℕ) (p c m : ℕ) (hc : 0 < c)
    (hp : ∀ i, c * count (r i) ≤ p)
    (hs : m * (∑ i, count (r i)) ≤ Fintype.card I * p) :
    m * (∑ i, r i) ≤ Fintype.card I * (p-c) := by
  have h (i) : p * r i ≤ (p-c) * count (r i) := by
    by_cases he : r i = 0
    · simp [he]
    have hu := hp i
    rw [count,if_neg he] at hu ⊢
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    rw [mul_add p,mul_one]
    omega
  by_cases hz : p = 0
  · have hr (i) : r i = 0 := by
      by_contra hn
      have := hp i
      rw [count,if_neg hn] at this
      have : 0 < c * (r i + 1) := by positivity
      omega
    simp [hr]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  rw [mul_left_comm p]
  refine (Nat.mul_le_mul_left m ht).trans ?_
  rw [mul_left_comm m]
  exact (Nat.mul_le_mul_left (p-c) hs).trans_eq (by ring)

/-- For a positive fixed rank, each part of the budget saves two edges.
If both fixed ranks vanish, use the individual bound on mixed weights. -/
theorem reserve {I : Type} [Fintype I] (r : I → ℕ) (k d p U H : ℕ)
    (hk : 0 < k) (hpay : U + H = 6*k*p) (hu : U ≤ 2*H)
    (hf : 12*k*count d ≤ U)
    (hp : ∀ i, 12*k*count (r i) ≤ H)
    (hm : ∀ i, 12*k*count (r i) ≤ 3*k*p)
    (hs : 48*k*(∑ i, count (r i)) ≤ Fintype.card I * H) :
    2 * (Fintype.card I * d + 4 * ∑ i, r i) ≤ Fintype.card I * (p-4) := by
  have hc : 0 < 12*k := by positivity
  by_cases hd : d = 0
  · have hs' : 24*k*(∑ i, count (r i)) ≤ Fintype.card I * (3*k*p) := by
      have hh := Nat.mul_le_mul_left (Fintype.card I) (show H ≤ 6*k*p by omega)
      nlinarith only [hs,hh]
    have ht := trim r _ _ _ hc hm hs'
    rw [show 12*k = 3*k*4 by ring,← Nat.mul_sub] at ht
    apply le_of_mul_le_mul_left _ (show 0 < 3*k by positivity)
    rw [hd]
    convert ht using 1 <;> ring
  rw [count,if_neg hd,mul_add,mul_one] at hf
  have h₀ := Nat.mul_le_mul_left (12*k) (show 1 ≤ d by omega)
  have hh : 12*k ≤ H := by omega
  have hf' : 12*k*d ≤ U - 12*k := by omega
  have ht := add_le_add (Nat.mul_le_mul_left (Fintype.card I) hf') (trim r _ _ _ hc hp hs)
  rw [← mul_add,show U - 12*k + (H - 12*k) = 6*k*(p-4) by rw [Nat.mul_sub, mul_comm _ 4]; omega] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 6*k by positivity)
  convert ht using 1 <;> ring

end
end RailBridge.SquareSwitch
