import ManyPairs.RateCuts

namespace RailBridge.Paired
open Finset
open scoped Classical

private theorem fin_sum_ite {k n a c : ℕ} (hn : n ≤ k) :
    (∑ i : Fin k, if i.val < n then a else c) = n * a + (k - n) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then a else c)]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hn]
  rw [sum_range_add]
  have h₁ (i : ℕ) (hi : i ∈ range n) : (if i < n then a else c) = a :=
    if_pos (mem_range.mp hi)
  rw [sum_congr rfl h₁]
  simp [nsmul_eq_mul]

private def sixthValue (k x t : ℕ) : ℕ :=
  if x ≤ 2 * k then
    if t < x - k then 2 else 1
  else if x ≤ 3 * k then
    if t < 3 * k - x then 2 else 3
  else if x ≤ 4 * k then
    if t < x - 3 * k then 4 else 3
  else if t < 5 * k - x then 4 else 5

private theorem sixthValue_bounds (k x t : ℕ) :
    1 ≤ sixthValue k x t ∧ sixthValue k x t ≤ 5 := by
  simp only [sixthValue]
  repeat' split
  all_goals omega

private theorem sixthValue_sum {k x : ℕ} (hx : k ≤ x ∧ x ≤ 5 * k) :
    (∑ i : Fin k, sixthValue k x i.val) = x := by
  simp only [sixthValue]
  by_cases h2 : x ≤ 2 * k
  · have hn : x - k ≤ k := by omega
    have hsub : x - k + k = x := Nat.sub_add_cancel hx.1
    have hrest : k - (x - k) + (x - k) = k := Nat.sub_add_cancel hn
    simp only [if_pos h2]
    rw [fin_sum_ite hn]
    omega
  simp only [if_neg h2]
  by_cases h3 : x ≤ 3 * k
  · have hn : 3 * k - x ≤ k := by omega
    have hsub : 3 * k - x + x = 3 * k := Nat.sub_add_cancel h3
    have hrest : k - (3 * k - x) + (3 * k - x) = k := Nat.sub_add_cancel hn
    simp only [if_pos h3]
    rw [fin_sum_ite hn]
    omega
  simp only [if_neg h3]
  by_cases h4 : x ≤ 4 * k
  · have hn : x - 3 * k ≤ k := by omega
    have hsub : x - 3 * k + 3 * k = x := Nat.sub_add_cancel (by omega)
    have hrest : k - (x - 3 * k) + (x - 3 * k) = k := Nat.sub_add_cancel hn
    simp only [if_pos h4]
    rw [fin_sum_ite hn]
    omega
  simp only [if_neg h4]
  have hn : 5 * k - x ≤ k := by omega
  have hsub : 5 * k - x + x = 5 * k := Nat.sub_add_cancel hx.2
  have hrest : k - (5 * k - x) + (5 * k - x) = k := Nat.sub_add_cancel hn
  rw [fin_sum_ite hn]
  omega

private theorem sixthValue_pair {k x y t : ℕ}
    (hx : k ≤ x ∧ x ≤ 5 * k) (hy : k ≤ y ∧ y ≤ 5 * k) (ht : t < k)
    (hlo : 4 * k ≤ x + y) (hhi : x + y ≤ 8 * k) :
    4 ≤ sixthValue k x t + sixthValue k y t ∧
      sixthValue k x t + sixthValue k y t ≤ 8 := by
  simp only [sixthValue]
  repeat' split
  all_goals omega

private theorem sixthValue_high {k x y t : ℕ}
    (hx : k ≤ x ∧ x ≤ 5 * k) (hy : k ≤ y ∧ y ≤ 5 * k) (ht : t < k)
    (hsum : x + y = 8 * k) : sixthValue k x t + sixthValue k y t = 8 := by
  simp only [sixthValue]
  repeat' split
  all_goals omega

private theorem sixthValue_low {k x y t : ℕ}
    (hx : k ≤ x ∧ x ≤ 5 * k) (hy : k ≤ y ∧ y ≤ 5 * k) (ht : t < k)
    (hsum : x + y = 4 * k) : sixthValue k x t + sixthValue k y t = 4 := by
  simp only [sixthValue]
  repeat' split
  all_goals omega

/-- One threshold preserves both tight pair totals and each edge mean. -/
theorem sixth_round {E : Type} {k : ℕ} (p : E → ℕ)
    (hp : ∀ e, k ≤ 6 * p e ∧ 6 * p e ≤ 5 * k) :
    ∃ b : Fin k → E → ℕ,
      (∀ i e, 1 ≤ b i e ∧ b i e ≤ 5) ∧
      (∀ e, (∑ i, b i e) = 6 * p e) ∧
      (∀ i e f, 2 * k ≤ 3 * (p e + p f) →
        3 * (p e + p f) ≤ 4 * k →
        4 ≤ b i e + b i f ∧ b i e + b i f ≤ 8) ∧
      (∀ i e f, 3 * (p e + p f) = 4 * k → b i e + b i f = 8) ∧
      (∀ i e f, 3 * (p e + p f) = 2 * k → b i e + b i f = 4) := by
  let b (i : Fin k) (e : E) : ℕ := sixthValue k (6 * p e) i.val
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e
    exact sixthValue_bounds _ _ _
  · intro e
    exact sixthValue_sum (hp e)
  · intro i e f hlo hhi
    have hlo' : 4 * k ≤ 6 * p e + 6 * p f := by omega
    have hhi' : 6 * p e + 6 * p f ≤ 8 * k := by omega
    exact sixthValue_pair (hp e) (hp f) i.isLt hlo' hhi'
  · intro i e f hsum
    have hsum' : 6 * p e + 6 * p f = 8 * k := by omega
    exact sixthValue_high (hp e) (hp f) i.isLt hsum'
  · intro i e f hsum
    have hsum' : 6 * p e + 6 * p f = 4 * k := by omega
    exact sixthValue_low (hp e) (hp f) i.isLt hsum'

#print axioms sixth_round

end RailBridge.Paired
