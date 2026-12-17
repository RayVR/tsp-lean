import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Polynomial

The polynomial `P k` is the sum of `k - X` and a multiple of `descPochhammer ℝ (k + 1)`.
At each integer from `0` to `k`, `descPochhammer ℝ (k + 1)` is zero.
Thus the added term is zero at each of those integers.
As a result, `P k` is equal to `k - X` on `0..k`.

For `1 ≤ k`, `P k` is the product of `k - X` and a second factor.
When `x < 0`, `k - x` is positive, and the parity weight makes the second factor `1` or more.
When `0 ≤ x ≤ k`, `k - x` is nonnegative, and `|(descPochhammer ℝ k).eval x|` is `k!` or less.
The parity weight is between `0` and `1`, and the second factor stays nonnegative.

When `x > k`, `k - x` is negative, and `(descPochhammer ℝ k).eval x` is `k!` or more.
The parity weight is `1` or more, and the second factor is nonpositive.
Both factors are nonpositive for `x > k`, and their product is nonnegative.
Thus `P k` is nonnegative on all of `ℝ`.
-/

namespace MatchingPolynomial

/-- Real certificate polynomial for the matching bound `k`. -/
noncomputable def P (k : ℕ) : Polynomial ℝ :=
  (Polynomial.C (k : ℝ) - Polynomial.X) *
    (1 - (if Odd k then 1 else Polynomial.X * Polynomial.C ((k : ℝ)⁻¹)) *
      descPochhammer ℝ k * Polynomial.C ((k.factorial : ℝ)⁻¹))

private lemma abs_eval_descPochhammer_le_factorial :
    ∀ (k : ℕ) (x : ℝ), 0 ≤ x → x ≤ (k : ℝ) →
      |(descPochhammer ℝ k).eval x| ≤ (k.factorial : ℝ)
  | 0, _, _, _ => by simp
  | k + 1, x, hx0, hxk => by
    by_cases hle : x ≤ (k : ℝ)
    · have ih := abs_eval_descPochhammer_le_factorial k x hx0 hle
      have hlast : |x - (k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [abs_of_nonpos (by linarith)]
        push_cast
        linarith
      rw [descPochhammer_succ_eval, abs_mul]
      calc
        |(descPochhammer ℝ k).eval x| * |x - (k : ℝ)|
          ≤ (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul ih hlast (abs_nonneg _) (Nat.cast_nonneg _)
        _ = ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
    · push_neg at hle
      have hge : (((k + 1 : ℕ) : ℝ) - 1) ≤ x := by
        push_cast
        linarith
      have hnonneg : 0 ≤ (descPochhammer ℝ (k + 1)).eval x :=
        descPochhammer_nonneg hge
      rw [abs_of_nonneg hnonneg]
      calc
        (descPochhammer ℝ (k + 1)).eval x
          ≤ (descPochhammer ℝ (k + 1)).eval ((k + 1 : ℕ) : ℝ) :=
            monotoneOn_descPochhammer_eval (k + 1) hge (Set.mem_Ici.mpr (sub_le_self _ zero_le_one)) hxk
        _ = ((k + 1).factorial : ℝ) := by
            rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

/-- The polynomial `P k` is nonnegative on `ℝ` when `1 ≤ k`. -/
theorem P_nonneg {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : 0 ≤ (P k).eval x := by
  have heval :
      (P k).eval x =
        ((k : ℝ) - x) *
          (1 - (if Odd k then (1 : ℝ) else x * (k : ℝ)⁻¹) *
            (descPochhammer ℝ k).eval x * (k.factorial : ℝ)⁻¹) := by
    simp only [P]
    split_ifs <;>
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X]
  rw [heval]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 0 < k)
  set c : ℝ := if Odd k then (1 : ℝ) else x * (k : ℝ)⁻¹ with hc_def
  by_cases hx0 : x < 0
  · have hpos : 0 < (-1 : ℝ) ^ k * (descPochhammer ℝ k).eval x := by
      rw [← ascPochhammer_eval_neg_eq_descPochhammer]
      exact ascPochhammer_pos k (-x) (neg_pos.mpr hx0)
    have hcfall : c * (descPochhammer ℝ k).eval x ≤ 0 := by
      by_cases hodd : Odd k
      · simp only [hc_def, hodd, ↓reduceIte, one_mul]
        rw [hodd.neg_one_pow] at hpos
        linarith
      · simp only [hc_def, hodd, ↓reduceIte]
        have heven : Even k := Nat.not_odd_iff_even.mp hodd
        rw [heven.neg_one_pow, one_mul] at hpos
        have hc_nonpos : x * (k : ℝ)⁻¹ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hx0.le (inv_nonneg.mpr hk_pos.le)
        exact mul_nonpos_of_nonpos_of_nonneg hc_nonpos hpos.le
    have hterm : c * (descPochhammer ℝ k).eval x * (k.factorial : ℝ)⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcfall (inv_nonneg.mpr hfac_pos.le)
    exact mul_nonneg (by linarith) (by linarith)
  · push_neg at hx0
    by_cases hxk : x ≤ (k : ℝ)
    · have hc_nonneg : 0 ≤ c := by
        by_cases hodd : Odd k
        · simp [hc_def, hodd]
        · simp only [hc_def, hodd, ↓reduceIte]
          exact mul_nonneg hx0 (inv_nonneg.mpr hk_pos.le)
      have hc_le_one : c ≤ 1 := by
        by_cases hodd : Odd k
        · simp [hc_def, hodd]
        · simp only [hc_def, hodd, ↓reduceIte]
          calc
            x * (k : ℝ)⁻¹ ≤ (k : ℝ) * (k : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hxk (inv_nonneg.mpr hk_pos.le)
            _ = 1 := mul_inv_cancel₀ hk_pos.ne'
      have hfall : (descPochhammer ℝ k).eval x ≤ (k.factorial : ℝ) :=
        (le_abs_self _).trans (abs_eval_descPochhammer_le_factorial k x hx0 hxk)
      have hcfall : c * (descPochhammer ℝ k).eval x ≤ (k.factorial : ℝ) := by
        calc
          c * (descPochhammer ℝ k).eval x ≤ c * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hfall hc_nonneg
          _ ≤ 1 * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le_one hfac_pos.le
          _ = (k.factorial : ℝ) := one_mul _
      have hterm : c * (descPochhammer ℝ k).eval x * (k.factorial : ℝ)⁻¹ ≤ 1 := by
        calc
          c * (descPochhammer ℝ k).eval x * (k.factorial : ℝ)⁻¹
            ≤ (k.factorial : ℝ) * (k.factorial : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hcfall (inv_nonneg.mpr hfac_pos.le)
          _ = 1 := mul_inv_cancel₀ hfac_pos.ne'
      exact mul_nonneg (by linarith) (by linarith)
    · push_neg at hxk
      have hc_ge_one : 1 ≤ c := by
        by_cases hodd : Odd k
        · simp [hc_def, hodd]
        · simp only [hc_def, hodd, ↓reduceIte]
          calc
            (1 : ℝ) = (k : ℝ) * (k : ℝ)⁻¹ := (mul_inv_cancel₀ hk_pos.ne').symm
            _ ≤ x * (k : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hxk.le (inv_nonneg.mpr hk_pos.le)
      have hfall : (k.factorial : ℝ) ≤ (descPochhammer ℝ k).eval x := by
        calc
          (k.factorial : ℝ) = (descPochhammer ℝ k).eval (k : ℝ) := by
            rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
          _ ≤ (descPochhammer ℝ k).eval x :=
            monotoneOn_descPochhammer_eval k (by simp) (by simp; linarith) hxk.le
      have hcfall : (k.factorial : ℝ) ≤ c * (descPochhammer ℝ k).eval x := by
        calc
          (k.factorial : ℝ) = 1 * (k.factorial : ℝ) := (one_mul _).symm
          _ ≤ c * (descPochhammer ℝ k).eval x :=
            mul_le_mul hc_ge_one hfall hfac_pos.le (by linarith)
      have hterm : 1 ≤ c * (descPochhammer ℝ k).eval x * (k.factorial : ℝ)⁻¹ := by
        calc
          (1 : ℝ) = (k.factorial : ℝ) * (k.factorial : ℝ)⁻¹ :=
            (mul_inv_cancel₀ hfac_pos.ne').symm
          _ ≤ c * (descPochhammer ℝ k).eval x * (k.factorial : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcfall (inv_nonneg.mpr hfac_pos.le)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- The polynomial `P k` is the sum of `k - X` and multiples of `descPochhammer ℝ (k + 1)`. -/
theorem P_decompose {k : ℕ} :
    ∃ a b : ℝ,
      P k = Polynomial.C (k : ℝ) - Polynomial.X +
        Polynomial.C a * descPochhammer ℝ (k + 1) +
        Polynomial.C b * (Polynomial.X * descPochhammer ℝ (k + 1)) ∧
      (Odd k → b = 0) ∧ |a| ≤ (k.factorial : ℝ)⁻¹ ∧
        |b| ≤ (k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
  by_cases hodd : Odd k
  · refine ⟨(k.factorial : ℝ)⁻¹, 0, ?_, fun _ => rfl,
      le_of_eq (abs_of_nonneg (by positivity)), by rw [abs_zero]; positivity⟩
    simp only [P, hodd, ↓reduceIte, map_zero, zero_mul, add_zero,
      descPochhammer_succ_right, Polynomial.C_eq_natCast]
    ring
  · refine ⟨0, (k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹, ?_, fun h => (hodd h).elim,
      by rw [abs_zero]; positivity, le_of_eq (abs_of_nonneg (by positivity))⟩
    simp only [P, hodd, ↓reduceIte, map_zero, zero_mul, add_zero, map_mul,
      descPochhammer_succ_right, Polynomial.C_eq_natCast]
    ring

/-- The degree of `P k` is `≤ 2 * d` when `k + 1 ≤ 2 * d`. -/
theorem P_degree {k d : ℕ} (h : k + 1 ≤ 2 * d) : (P k).natDegree ≤ 2 * d := by
  rcases P_decompose (k := k) with ⟨a, b, hP, hodd, _, _⟩
  rw [hP]
  have hlin : (Polynomial.C (k : ℝ) - Polynomial.X).natDegree ≤ 2 * d := by
    have hsub : (Polynomial.C (k : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      calc
        (Polynomial.C (k : ℝ) - Polynomial.X).natDegree
          ≤ max (Polynomial.C (k : ℝ)).natDegree (Polynomial.X : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ = 1 := by simp
    omega
  have ha : (Polynomial.C a * descPochhammer ℝ (k + 1)).natDegree ≤ 2 * d := by
    have h1 :
        (Polynomial.C a * descPochhammer ℝ (k + 1)).natDegree ≤
          (descPochhammer ℝ (k + 1)).natDegree :=
      Polynomial.natDegree_C_mul_le a (descPochhammer ℝ (k + 1))
    rw [descPochhammer_natDegree] at h1
    omega
  have hb :
      (Polynomial.C b * (Polynomial.X * descPochhammer ℝ (k + 1))).natDegree ≤ 2 * d := by
    by_cases hk : Odd k
    · simp [hodd hk]
    · have heven : Even k := Nat.not_odd_iff_even.mp hk
      rcases heven with ⟨m, hm⟩
      have h1 :
          (Polynomial.C b * (Polynomial.X * descPochhammer ℝ (k + 1))).natDegree ≤
            (Polynomial.X * descPochhammer ℝ (k + 1)).natDegree :=
        Polynomial.natDegree_C_mul_le b _
      have h2 :
          (Polynomial.X * descPochhammer ℝ (k + 1)).natDegree ≤
            (Polynomial.X : Polynomial ℝ).natDegree + (descPochhammer ℝ (k + 1)).natDegree :=
        Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X, descPochhammer_natDegree] at h2
      omega
  exact Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le hlin ha) hb

end MatchingPolynomial

#print axioms MatchingPolynomial.P_nonneg
#print axioms MatchingPolynomial.P_degree
#print axioms MatchingPolynomial.P_decompose
