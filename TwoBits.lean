import OddMatching

/-!
# Two-bit lower bound

Two Boolean indicators with weight one half divide a finite distribution into four cells.
Opposite cells have equal mass.
Each opposite pair gives a lower bound on its part of the sum.
-/

namespace OddMatching
open Finset

private theorem pair_bound {I : Type} [Fintype I] (p c : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S T : Finset I) (n : ℝ) (hm : ∑ i ∈ S, p i = ∑ j ∈ T, p j)
    (h : ∀ i ∈ S, ∀ j ∈ T, n ≤ c i + c j) :
    (∑ i ∈ S, p i) * n ≤ (∑ i ∈ S, p i * c i) + (∑ j ∈ T, p j * c j) := by
  have hm0 : 0 ≤ ∑ i ∈ S, p i := sum_nonneg fun i _ => hp i
  rcases eq_or_lt_of_le hm0 with hz | hpos
  · have hS : ∀ i ∈ S, p i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hz.symm
    have hT : ∀ j ∈ T, p j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp (hm.symm.trans hz.symm)
    have hwS : ∑ i ∈ S, p i * c i = 0 := sum_eq_zero fun i hi => by rw [hS i hi, zero_mul]
    have hwT : ∑ j ∈ T, p j * c j = 0 := sum_eq_zero fun j hj => by rw [hT j hj, zero_mul]
    rw [← hz, hwS, hwT, zero_mul, add_zero]
  · have hprod :
        ∑ i ∈ S, ∑ j ∈ T, p i * p j * n ≤
          ∑ i ∈ S, ∑ j ∈ T, (p i * c i * p j + p i * (p j * c j)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have hij : p i * p j * n ≤ p i * p j * (c i + c j) :=
        mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (hp i) (hp j))
      linarith
    have hlhs :
        ∑ i ∈ S, ∑ j ∈ T, p i * p j * n = (∑ i ∈ S, p i) * (∑ j ∈ T, p j) * n := by
      simp only [← sum_mul, ← mul_sum]
    have hrhs :
        ∑ i ∈ S, ∑ j ∈ T, (p i * c i * p j + p i * (p j * c j)) =
          (∑ i ∈ S, p i * c i) * (∑ j ∈ T, p j) + (∑ i ∈ S, p i) * (∑ j ∈ T, p j * c j) := by
      simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [hlhs, hrhs, ← hm] at hprod
    have hmul :
        (∑ i ∈ S, p i) * ((∑ i ∈ S, p i) * n) ≤
          (∑ i ∈ S, p i) * ((∑ i ∈ S, p i * c i) + (∑ j ∈ T, p j * c j)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hpos

/-- Two Boolean indicators with weight one half and an opposite-pair bound give a lower bound on two times the sum. -/
theorem two_bits {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A B : I → Bool)
    (ha : (∑ i, p i * (if A i then 2 else 0)) = 1)
    (hb : (∑ i, p i * (if B i then 2 else 0)) = 1)
    (c : I → ℝ) (n : ℝ)
    (h : ∀ i j, A i ≠ A j → B i ≠ B j → n ≤ c i + c j) :
    n ≤ 2 * ∑ i, p i * c i := by
  let S (a b : Bool) : Finset I := univ.filter fun i => A i = a ∧ B i = b
  have hpart (f : I → ℝ) :
      ∑ i, f i =
        (∑ i ∈ S false false, f i) + (∑ i ∈ S false true, f i) +
        (∑ i ∈ S true false, f i) + (∑ i ∈ S true true, f i) := by
    simp only [S, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases A i <;> cases B i <;> simp
  have hA :
      ∑ i, p i * (if A i then 2 else 0) =
        2 * ((∑ i ∈ S true false, p i) + (∑ i ∈ S true true, p i)) := by
    simp only [S, sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases A i <;> cases B i <;> simp [mul_comm]
  have hB :
      ∑ i, p i * (if B i then 2 else 0) =
        2 * ((∑ i ∈ S false true, p i) + (∑ i ∈ S true true, p i)) := by
    simp only [S, sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases A i <;> cases B i <;> simp [mul_comm]
  have hp1 := hpart p
  have hm00 : ∑ i ∈ S false false, p i = ∑ i ∈ S true true, p i := by linarith
  have hm01 : ∑ i ∈ S false true, p i = ∑ i ∈ S true false, p i := by linarith
  have hmhalf : (∑ i ∈ S false false, p i) + (∑ i ∈ S false true, p i) = 1 / 2 := by linarith
  have h00 := pair_bound p c hp (S false false) (S true true) n hm00 fun i hi j hj => by
    simp only [S, mem_filter, mem_univ, true_and] at hi hj
    exact h i j (by rw [hi.1, hj.1]; decide) (by rw [hi.2, hj.2]; decide)
  have h01 := pair_bound p c hp (S false true) (S true false) n hm01 fun i hi j hj => by
    simp only [S, mem_filter, mem_univ, true_and] at hi hj
    exact h i j (by rw [hi.1, hj.1]; decide) (by rw [hi.2, hj.2]; decide)
  have hpc := hpart fun i => p i * c i
  have hsum :
      ((∑ i ∈ S false false, p i) + (∑ i ∈ S false true, p i)) * n ≤ ∑ i, p i * c i := by
    rw [add_mul]
    linarith
  rw [hmhalf] at hsum
  linarith

#print axioms two_bits

end OddMatching
