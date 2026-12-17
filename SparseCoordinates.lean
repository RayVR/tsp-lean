import IncidenceLabels
import SignCode
import SparseDistance

/-!
# Parameters for sparse Euclidean coordinates

The dimension makes the sign-code failure probability smaller than one.
-/

namespace SparseEmbedding

noncomputable section

/-- The inner-product error used by the sparse coordinates. -/
def codeError : ℝ := 1 / 10 ^ 12

/-- The dimension used for a graph with `N` vertices. -/
def codeDimension (N : ℕ) : ℕ :=
  ⌈(10 : ℝ) ^ 25 * (1 + Real.log (N + 5))⌉₊

theorem codeError_pos : 0 < codeError := by
  norm_num [codeError]

theorem codeDimension_pos (N : ℕ) : 1 ≤ codeDimension N := by
  rw [Nat.one_le_iff_ne_zero]
  apply Nat.ne_of_gt
  rw [codeDimension, Nat.ceil_pos]
  have hlog : 0 ≤ Real.log ((N + 5 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 5 by omega))
  have hlog' : 0 ≤ Real.log ((N : ℝ) + 5) := by simpa using hlog
  positivity

theorem codeDimension_bound (N : ℕ) :
    (codeDimension N : ℝ) ≤ 10 ^ 26 * (1 + Real.log (N + 5)) := by
  have hlog : 0 ≤ Real.log ((N + 5 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 5 by omega))
  have hlog' : 0 ≤ Real.log ((N : ℝ) + 5) := by simpa using hlog
  have hx : 0 ≤ (10 : ℝ) ^ 25 * (1 + Real.log (N + 5)) := by positivity
  have hc := Nat.ceil_lt_add_one hx
  have hone : (1 : ℝ) ≤ 9 * (10 : ℝ) ^ 25 * (1 + Real.log (N + 5)) := by
    have : (1 : ℝ) ≤ 1 + Real.log (N + 5) := by linarith
    nlinarith [show (1 : ℝ) ≤ 9 * 10 ^ 25 by norm_num]
  change (↑⌈(10 : ℝ) ^ 25 * (1 + Real.log (N + 5))⌉₊ : ℝ) ≤ _
  apply le_of_lt
  calc
    (↑⌈(10 : ℝ) ^ 25 * (1 + Real.log (N + 5))⌉₊ : ℝ)
        < (10 : ℝ) ^ 25 * (1 + Real.log (N + 5)) + 1 := hc
    _ ≤ (10 : ℝ) ^ 25 * (1 + Real.log (N + 5)) +
        9 * 10 ^ 25 * (1 + Real.log (N + 5)) := add_le_add_left hone _
    _ = 10 ^ 26 * (1 + Real.log (N + 5)) := by ring

private theorem exp_log_power (x : ℝ) (hx : 0 < x) :
    Real.exp (-5 * (1 + Real.log x)) = Real.exp (-5) / x ^ 5 := by
  rw [show -5 * (1 + Real.log x) = -5 + -(5 * Real.log x) by ring,
    Real.exp_add, Real.exp_neg]
  have hp : Real.exp (5 * Real.log x) = x ^ 5 := by
    rw [show (5 : ℝ) * Real.log x = (↑(5 : ℕ) : ℝ) * Real.log x by norm_num,
      Real.exp_nat_mul, Real.exp_log hx]
  rw [Real.exp_neg, hp]
  ring

/-- The selected dimension admits all required sign vectors. -/
theorem code_condition (N m : ℕ) (hm : m ≤ (N + 5) ^ 2) :
    (m : ℝ) *
        (2 * Real.exp (-(codeError ^ 2 * codeDimension N) / 2)) < 1 := by
  let x : ℝ := N + 5
  have hx5 : 5 ≤ x := by
    dsimp [x]
    norm_num
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx5
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hd : (10 : ℝ) ^ 25 * (1 + Real.log x) ≤ codeDimension N := by
    dsimp [x]
    exact Nat.le_ceil _
  have hscale : 5 * (1 + Real.log x) ≤
      codeError ^ 2 * codeDimension N / 2 := by
    calc
      5 * (1 + Real.log x) =
          codeError ^ 2 * ((10 : ℝ) ^ 25 * (1 + Real.log x)) / 2 := by
        norm_num [codeError]
        ring
      _ ≤ codeError ^ 2 * codeDimension N / 2 := by
        gcongr
  have hexp : Real.exp (-(codeError ^ 2 * codeDimension N) / 2) ≤
      Real.exp (-5 * (1 + Real.log x)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hmreal : (m : ℝ) ≤ x ^ 2 := by
    dsimp [x]
    exact_mod_cast hm
  have hsmall : x ^ 2 * (2 * Real.exp (-5 * (1 + Real.log x))) < 1 := by
    rw [exp_log_power x hx]
    have he : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hxpow : 125 ≤ x ^ 3 := by nlinarith [sq_nonneg (x - 5)]
    calc
      x ^ 2 * (2 * (Real.exp (-5) / x ^ 5))
          < x ^ 2 * (2 * (1 / x ^ 5)) := by
        gcongr
      _ = 2 / x ^ 3 := by field_simp; ring
      _ ≤ 2 / 125 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hxpow
      _ < 1 := by norm_num
  calc
    (m : ℝ) * (2 * Real.exp (-(codeError ^ 2 * codeDimension N) / 2))
        ≤ x ^ 2 * (2 * Real.exp (-(codeError ^ 2 * codeDimension N) / 2)) := by
      gcongr
    _ ≤ x ^ 2 * (2 * Real.exp (-5 * (1 + Real.log x))) := by
      gcongr
    _ < 1 := hsmall

#print axioms codeDimension_bound
#print axioms code_condition

end

end SparseEmbedding
