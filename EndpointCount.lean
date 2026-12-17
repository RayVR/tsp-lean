import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TourDecomposition
open Finset

variable {V : Type*} [Fintype V]

/-- A bound on the number of names of each length gives a bound on their
total weight. A name of length d has weight 4^(-d). -/
theorem name_mass (q : V → ℕ) {A : ℕ}
    (hq : ∀ d, (univ.filter (fun v => q v = d)).card ≤ A * 2 ^ d) :
    ∑ v, (1 / 4 : ℝ) ^ q v ≤ 2 * (A : ℝ) := by
  let m := univ.sup q + 1
  have hmem : ∀ v ∈ univ, q v ∈ range m := by
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hv))
  rw [← sum_fiberwise_of_maps_to hmem]
  calc
    _ ≤ ∑ i ∈ range m, (A : ℝ) * (1/2 : ℝ) ^ i := by
      refine sum_le_sum (fun i _ => ?_)
      calc
        _ = ((univ.filter (fun v => q v = i)).card : ℝ) * (1 / 4 : ℝ) ^ i := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
        _ ≤ ((A : ℝ) * 2 ^ i) * (1 / 4 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq i) (by positivity)
        _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
      have h := geom_sum_mul (1 / 2 : ℝ) m
      linarith only [h, show 0 ≤ (1 / 2 : ℝ) ^ m by positivity]

/-- Ordered lists of names include all orders of the path endpoints. -/
theorem word_count (q : V → ℕ) (w B : ℕ) {A : ℕ}
    (hq : ∀ d, (univ.filter (fun v => q v = d)).card ≤ A * 2 ^ d) :
    (univ.filter (fun f : Fin w → V => ∑ i, q (f i) ≤ B)).card ≤
      4 ^ B * (2 * A) ^ w := by
  classical
  let S := univ.filter (fun f : Fin w → V => ∑ i, q (f i) ≤ B)
  have h : (S.card : ℝ) * (1 / 4 : ℝ) ^ B ≤ (2 * (A : ℝ)) ^ w := by
    calc
      _ = ∑ _f ∈ S, (1 / 4 : ℝ) ^ B := by simp
      _ ≤ ∑ f ∈ S, ∏ i, (1 / 4 : ℝ) ^ q (f i) := by
        apply sum_le_sum
        intro f hf
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hf).2
      _ ≤ ∑ f : Fin w → V, ∏ i, (1 / 4 : ℝ) ^ q (f i) :=
        sum_le_univ_sum_of_nonneg (by intros; positivity)
      _ = (∑ v, (1 / 4 : ℝ) ^ q v) ^ w := by
        rw [← Fintype.prod_sum (κ := fun _ : Fin w => V)
          (fun _ v => (1 / 4 : ℝ) ^ q v)]
        simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (name_mass q hq) w
  rw [div_pow, one_pow, ← div_eq_mul_one_div] at h
  have h' := (div_le_iff₀ (by positivity : (0:ℝ) < 4 ^ B)).mp h
  rw [mul_comm] at h'
  exact_mod_cast h'

/-- The choice of an ancestor costs one more power of n.
The factorial uses only the number of slots. -/
theorem ancestor_choices (L w : ℕ) :
    (L + 1) ^ w ≤ w.factorial * 2 ^ (L + w) := by
  refine (Nat.pow_succ_le_ascFactorial _ _).trans ?_
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  apply Nat.mul_le_mul_left
  by_cases h : L + w = 0
  · simp [show w = 0 by omega, show L = 0 by omega]
  exact (Nat.choose_le_two_pow _ _ (by omega)).le

/-- The number K of dirty vertices does not change the polynomial exponent.
Here b bounds the clean arcs in each direction and H is the height. -/
theorem polynomial_word_bound (q : V → ℕ) (w b H K L : ℕ)
    (hn : 2 ^ L ≤ 2 * Fintype.card V) (hH : H ≤ 3 * L)
    (hq : ∀ d, (univ.filter (fun v => q v = d)).card ≤
      (2 * (H * K + 1)) * 2 ^ d) :
    (univ.filter (fun f : Fin w → V => ∑ i, q (f i) ≤ (H + L) * b)).card ≤
      (2 * Fintype.card V) ^ (8 * b + 1) * (24 * (K + 1)) ^ w * w.factorial := by
  refine (word_count q w _ hq).trans ?_
  have hbase : 2 * (2 * (H * K + 1)) ≤ 12 * (K + 1) * (L + 1) := by
    nlinarith [Nat.mul_le_mul_right K hH]
  have hp : 4 ^ ((H + L) * b) ≤ (2 ^ L) ^ (8 * b) := by
    rw [← pow_mul, show (4:ℕ) = 2 ^ 2 by decide, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_right b hH]
  calc
    _ ≤ (2 ^ L) ^ (8 * b) * (12 * (K+1) * (L+1)) ^ w :=
      Nat.mul_le_mul hp (Nat.pow_le_pow_left hbase _)
    _ ≤ (2 ^ L) ^ (8 * b) * ((12 * (K+1)) ^ w * (w.factorial * 2^(L+w))) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ancestor_choices L w))
    _ = (2 ^ L) ^ (8 * b + 1) * (24 * (K+1)) ^ w * w.factorial := by
      rw [pow_succ, pow_add, show 24 * (K+1) = 2 * (12 * (K+1)) by ring,
        mul_pow (2:ℕ) (12 * (K+1)) w]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _))

#print axioms name_mass
#print axioms word_count
#print axioms polynomial_word_bound

end TourDecomposition
