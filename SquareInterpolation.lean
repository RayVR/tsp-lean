import SquareDenominator
import Mathlib.LinearAlgebra.Lagrange

/-!
This file shows Lagrange interpolation weights at `1 + B * j ^ 2` for `0 ≤ j ≤ d`.
The proof uses `Lagrange.basis` at `0` to get the weights.
The weight at `j = 0` obeys `1 ≤ w 0` and `w 0 ≤ 1 / (1 - 2 / B)`.
The theorem `square_denominator` gives `|w j| ≤ w 0 * (2 / (B * j ^ 2))` for `1 ≤ j ≤ d`.
The sum of these bounds gives the upper bound `1 + 16 / B` for `8 ≤ B`.
-/

namespace DirectedGap

private def sqNode (B j : ℕ) : ℝ :=
  ((1 + B * j ^ 2 : ℕ) : ℝ)

private theorem sqNode_eq (B j : ℕ) : sqNode B j = 1 + (B : ℝ) * (j : ℝ) ^ 2 := by
  simp [sqNode]

private theorem sqNode_injective {B : ℕ} (hB : 0 < B) : Function.Injective (sqNode B) := by
  intro i j hij
  have hnat : 1 + B * i ^ 2 = 1 + B * j ^ 2 := by
    unfold sqNode at hij
    exact_mod_cast hij
  have hmul : B * i ^ 2 = B * j ^ 2 := Nat.add_left_cancel hnat
  have hsq : i ^ 2 = j ^ 2 := Nat.eq_of_mul_eq_mul_left hB hmul
  nlinarith

private noncomputable def sqWeight (d B j : ℕ) : ℝ :=
  (Lagrange.basis (Finset.range (d + 1)) (sqNode B) j).eval 0

private theorem eval_basisDivisor_zero (x y : ℝ) :
    (Lagrange.basisDivisor x y).eval 0 = y / (y - x) := by
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub]
  rw [show x - y = -(y - x) by ring, inv_neg, neg_mul_neg, div_eq_mul_inv, mul_comm]

private theorem range_succ_erase_zero (d : ℕ) :
    (Finset.range (d + 1)).erase 0 = Finset.Icc 1 d := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
  omega

private theorem range_succ_erase_erase_zero (d j : ℕ) :
    ((Finset.range (d + 1)).erase j).erase 0 = (Finset.Icc 1 d).erase j := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
  omega

private theorem sqWeight_zero_eq (d B : ℕ) (hB : 0 < B) :
    sqWeight d B 0 = ∏ k ∈ Finset.Icc 1 d, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2)) := by
  unfold sqWeight Lagrange.basis
  rw [Polynomial.eval_prod, range_succ_erase_zero]
  refine Finset.prod_congr rfl ?_
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hB_ne : (B : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  rw [eval_basisDivisor_zero, sqNode_eq, sqNode_eq]
  field_simp
  ring

private theorem one_le_sqWeight_zero (d B : ℕ) (hB : 0 < B) : 1 ≤ sqWeight d B 0 := by
  rw [sqWeight_zero_eq d B hB]
  calc
    (1 : ℝ) = ∏ _k ∈ Finset.Icc 1 d, (1 : ℝ) := by simp
    _ ≤ ∏ k ∈ Finset.Icc 1 d, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2)) := by
      refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
      intro k _
      have hnonneg : (0 : ℝ) ≤ 1 / ((B : ℝ) * (k : ℝ) ^ 2) := by positivity
      linarith

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have ha0_t : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have ha1_t : ∀ i ∈ t, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih ha0_t ha1_t
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : 0 ≤ 1 - a x := sub_nonneg.mpr (ha1 x (Finset.mem_insert_self x t))
    have hsum : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg ha0_t
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    nlinarith

private theorem sum_inv_sq_le_two_sub (d : ℕ) (hd : 1 ≤ d) :
    (∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 - 1 / (d : ℝ) := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      norm_num
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hih := ih hn1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hstep : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        have h1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdiff :
            1 / (n : ℝ) - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1) ^ 2 =
              1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
          field_simp
          ring
        have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by positivity
        linarith
      linarith

private theorem sum_inv_sq_le_two (d : ℕ) :
    (∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
  by_cases hd : d = 0
  · subst hd
    norm_num
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hsub := sum_inv_sq_le_two_sub d hd1
    have hnonneg : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    linarith

private theorem sqWeight_zero_le (d B : ℕ) (hB : 8 ≤ B) :
    sqWeight d B 0 ≤ 1 / (1 - 2 / (B : ℝ)) := by
  have hB_pos : 0 < B := by omega
  have hB_real : (8 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  let u : ℕ → ℝ := fun k => 1 / ((B : ℝ) * (k : ℝ) ^ 2)
  have hu0 : ∀ k ∈ Finset.Icc 1 d, 0 ≤ u k := by
    intro k _
    dsimp [u]
    positivity
  have hu1 : ∀ k ∈ Finset.Icc 1 d, u k ≤ 1 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : (1 : ℝ) ≤ (B : ℝ) * (k : ℝ) ^ 2 := by nlinarith
    dsimp [u]
    exact div_le_one_of_le₀ hden (by linarith)
  have hprod_le : sqWeight d B 0 * (∏ k ∈ Finset.Icc 1 d, (1 - u k)) ≤ 1 := by
    rw [sqWeight_zero_eq d B hB_pos]
    change (∏ k ∈ Finset.Icc 1 d, (1 + u k)) * (∏ k ∈ Finset.Icc 1 d, (1 - u k)) ≤ 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one ?_ ?_
    · intro k hk
      have h0 := hu0 k hk
      have h1 := hu1 k hk
      nlinarith
    · intro k hk
      have h0 := hu0 k hk
      nlinarith
  have hsum_u : (∑ k ∈ Finset.Icc 1 d, u k) ≤ 2 / (B : ℝ) := by
    have hfactor :
        (∑ k ∈ Finset.Icc 1 d, u k) =
          (1 / (B : ℝ)) * (∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      dsimp [u]
      ring
    rw [hfactor]
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    have hsum2 := sum_inv_sq_le_two d
    calc
      (1 / (B : ℝ)) * (∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) ^ 2)
          ≤ (1 / (B : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsum2 hinv_nonneg
      _ = 2 / (B : ℝ) := by ring
  have hprod_ge : 1 - 2 / (B : ℝ) ≤ ∏ k ∈ Finset.Icc 1 d, (1 - u k) := by
    have hbern := one_sub_sum_le_prod_one_sub (Finset.Icc 1 d) u hu0 hu1
    linarith
  have hden_pos : (0 : ℝ) < 1 - 2 / (B : ℝ) := by
    have hdiv : 2 / (B : ℝ) ≤ 2 / 8 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB_real
    linarith
  have hw0_nonneg : 0 ≤ sqWeight d B 0 := by
    linarith [one_le_sqWeight_zero d B hB_pos]
  have hmul_le : sqWeight d B 0 * (1 - 2 / (B : ℝ)) ≤ 1 := by
    calc
      sqWeight d B 0 * (1 - 2 / (B : ℝ))
          ≤ sqWeight d B 0 * (∏ k ∈ Finset.Icc 1 d, (1 - u k)) :=
            mul_le_mul_of_nonneg_left hprod_ge hw0_nonneg
      _ ≤ 1 := hprod_le
  exact (le_div_iff₀ hden_pos).mpr hmul_le

private theorem abs_sqWeight_le (d B j : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hd : j ≤ d) :
    |sqWeight d B j| ≤ sqWeight d B 0 * (2 / ((B : ℝ) * (j : ℝ) ^ 2)) := by
  have h0_mem : 0 ∈ (Finset.range (d + 1)).erase j := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hw_eq :
      sqWeight d B j =
        (sqNode B 0 / (sqNode B 0 - sqNode B j)) *
          ∏ k ∈ (Finset.Icc 1 d).erase j, (sqNode B k / (sqNode B k - sqNode B j)) := by
    unfold sqWeight Lagrange.basis
    rw [Polynomial.eval_prod]
    rw [← Finset.mul_prod_erase ((Finset.range (d + 1)).erase j)
      (fun k => (Lagrange.basisDivisor (sqNode B j) (sqNode B k)).eval 0) h0_mem]
    rw [eval_basisDivisor_zero, range_succ_erase_erase_zero]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro k _
    exact eval_basisDivisor_zero (sqNode B j) (sqNode B k)
  have habs0 : |sqNode B 0 / (sqNode B 0 - sqNode B j)| = 1 / ((B : ℝ) * (j : ℝ) ^ 2) := by
    rw [sqNode_eq, sqNode_eq, abs_div]
    simp only [Nat.cast_zero]
    have hnum : |(1 : ℝ) + (B : ℝ) * (0 : ℝ) ^ 2| = 1 := by norm_num
    have hsub :
        (1 : ℝ) + (B : ℝ) * (0 : ℝ) ^ 2 - (1 + (B : ℝ) * (j : ℝ) ^ 2) =
          -((B : ℝ) * (j : ℝ) ^ 2) := by ring
    rw [hnum, hsub, abs_neg, abs_of_nonneg (by positivity)]
  have hterm :
      ∀ k ∈ (Finset.Icc 1 d).erase j,
        |sqNode B k / (sqNode B k - sqNode B j)| =
          (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2)) * ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
    intro k hk
    have hk_ne_j : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsq_ne : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by
      intro hzero
      have hsq_nat : k ^ 2 = j ^ 2 := by
        have hreal : (k : ℝ) ^ 2 = (j : ℝ) ^ 2 := sub_eq_zero.mp hzero
        exact_mod_cast hreal
      have : k = j := by nlinarith
      exact hk_ne_j this
    have habs_ne : |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| ≠ 0 := abs_ne_zero.mpr hsq_ne
    rw [sqNode_eq, sqNode_eq, abs_div]
    have hnum : |1 + (B : ℝ) * (k : ℝ) ^ 2| = 1 + (B : ℝ) * (k : ℝ) ^ 2 :=
      abs_of_nonneg (by positivity)
    have hden :
        |1 + (B : ℝ) * (k : ℝ) ^ 2 - (1 + (B : ℝ) * (j : ℝ) ^ 2)| =
          (B : ℝ) * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
      have hdiff :
          1 + (B : ℝ) * (k : ℝ) ^ 2 - (1 + (B : ℝ) * (j : ℝ) ^ 2) =
            (B : ℝ) * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt hB_pos)]
    rw [hnum, hden]
    field_simp
    ring
  have habs_eq :
      |sqWeight d B j| =
        (1 / ((B : ℝ) * (j : ℝ) ^ 2)) *
          ((∏ k ∈ (Finset.Icc 1 d).erase j, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2))) *
            (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|))) := by
    rw [hw_eq, abs_mul, habs0, Finset.abs_prod, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl hterm
  have hprod1_le :
      (∏ k ∈ (Finset.Icc 1 d).erase j, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2))) ≤ sqWeight d B 0 := by
    have hj_mem : j ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hj, hd⟩
    have hmul :
        (1 + 1 / ((B : ℝ) * (j : ℝ) ^ 2)) *
            (∏ k ∈ (Finset.Icc 1 d).erase j, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2))) =
          sqWeight d B 0 := by
      rw [sqWeight_zero_eq d B hB]
      exact Finset.mul_prod_erase (Finset.Icc 1 d)
        (fun k => 1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2)) hj_mem
    have hprod1_nonneg :
        0 ≤ ∏ k ∈ (Finset.Icc 1 d).erase j, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2)) := by
      refine Finset.prod_nonneg ?_
      intro k _
      positivity
    have hj_ge : 1 ≤ 1 + 1 / ((B : ℝ) * (j : ℝ) ^ 2) := by
      have : (0 : ℝ) ≤ 1 / ((B : ℝ) * (j : ℝ) ^ 2) := by positivity
      linarith
    nlinarith
  have hprod2_le :
      (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) ≤ 2 :=
    square_denominator d j hj hd
  have hprod2_nonneg :
      0 ≤ ∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
    refine Finset.prod_nonneg ?_
    intro k _
    positivity
  have hw0_nonneg : 0 ≤ sqWeight d B 0 := by
    linarith [one_le_sqWeight_zero d B hB]
  have hprod_mul_le :
      (∏ k ∈ (Finset.Icc 1 d).erase j, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2))) *
          (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) ≤
        sqWeight d B 0 * 2 :=
    mul_le_mul hprod1_le hprod2_le hprod2_nonneg hw0_nonneg
  have hcoef_nonneg : (0 : ℝ) ≤ 1 / ((B : ℝ) * (j : ℝ) ^ 2) := by positivity
  rw [habs_eq]
  calc
    (1 / ((B : ℝ) * (j : ℝ) ^ 2)) *
        ((∏ k ∈ (Finset.Icc 1 d).erase j, (1 + 1 / ((B : ℝ) * (k : ℝ) ^ 2))) *
          (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)))
        ≤ (1 / ((B : ℝ) * (j : ℝ) ^ 2)) * (sqWeight d B 0 * 2) :=
          mul_le_mul_of_nonneg_left hprod_mul_le hcoef_nonneg
    _ = sqWeight d B 0 * (2 / ((B : ℝ) * (j : ℝ) ^ 2)) := by ring

private theorem sum_abs_sqWeight_le (d B : ℕ) (hB : 8 ≤ B) :
    (∑ j ∈ Finset.range (d + 1), |sqWeight d B j|) ≤ 1 + 16 / (B : ℝ) := by
  have hB_pos : 0 < B := by omega
  have hB_real : (8 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
  have hsplit :
      (∑ j ∈ Finset.range (d + 1), |sqWeight d B j|) =
        |sqWeight d B 0| + ∑ j ∈ Finset.Icc 1 d, |sqWeight d B j| := by
    rw [← Finset.add_sum_erase (Finset.range (d + 1)) (fun j => |sqWeight d B j|) h0_mem]
    rw [range_succ_erase_zero]
  have hw0_nonneg : 0 ≤ sqWeight d B 0 := by
    linarith [one_le_sqWeight_zero d B hB_pos]
  have habs0 : |sqWeight d B 0| = sqWeight d B 0 := abs_of_nonneg hw0_nonneg
  have htail :
      (∑ j ∈ Finset.Icc 1 d, |sqWeight d B j|) ≤ sqWeight d B 0 * (4 / (B : ℝ)) := by
    have hterm_le :
        (∑ j ∈ Finset.Icc 1 d, |sqWeight d B j|) ≤
          ∑ j ∈ Finset.Icc 1 d, (sqWeight d B 0 * (2 / ((B : ℝ) * (j : ℝ) ^ 2))) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact abs_sqWeight_le d B j hB_pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hfactor :
        (∑ j ∈ Finset.Icc 1 d, (sqWeight d B 0 * (2 / ((B : ℝ) * (j : ℝ) ^ 2)))) =
          (2 * sqWeight d B 0 / (B : ℝ)) * (∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    have hcoef_nonneg : 0 ≤ 2 * sqWeight d B 0 / (B : ℝ) := by positivity
    calc
      (∑ j ∈ Finset.Icc 1 d, |sqWeight d B j|)
          ≤ (2 * sqWeight d B 0 / (B : ℝ)) * (∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j : ℝ) ^ 2) := by
            rw [← hfactor]
            exact hterm_le
      _ ≤ (2 * sqWeight d B 0 / (B : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_two d) hcoef_nonneg
      _ = sqWeight d B 0 * (4 / (B : ℝ)) := by ring
  have hsum_w0 :
      (∑ j ∈ Finset.range (d + 1), |sqWeight d B j|) ≤
        sqWeight d B 0 * (1 + 4 / (B : ℝ)) := by
    rw [hsplit, habs0]
    linarith
  have hw0_le := sqWeight_zero_le d B hB
  have hmult_nonneg : (0 : ℝ) ≤ 1 + 4 / (B : ℝ) := by positivity
  have hratio_le :
      (1 / (1 - 2 / (B : ℝ))) * (1 + 4 / (B : ℝ)) ≤ 1 + 16 / (B : ℝ) := by
    have hden_pos : (0 : ℝ) < 1 - 2 / (B : ℝ) := by
      have hdiv : 2 / (B : ℝ) ≤ 2 / 8 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB_real
      linarith
    have hrewrite :
        (1 / (1 - 2 / (B : ℝ))) * (1 + 4 / (B : ℝ)) = (1 + 4 / (B : ℝ)) / (1 - 2 / (B : ℝ)) := by
      ring
    rw [hrewrite, div_le_iff₀ hden_pos]
    have hB_pos_real : (0 : ℝ) < (B : ℝ) := by linarith
    have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos_real
    have hdiff :
        (1 + 16 / (B : ℝ)) * (1 - 2 / (B : ℝ)) - (1 + 4 / (B : ℝ)) =
          (10 * (B : ℝ) - 32) / (B : ℝ) ^ 2 := by
      field_simp
      ring
    have hdiff_nonneg : (0 : ℝ) ≤ (10 * (B : ℝ) - 32) / (B : ℝ) ^ 2 := by
      apply div_nonneg
      · linarith
      · positivity
    linarith
  calc
    (∑ j ∈ Finset.range (d + 1), |sqWeight d B j|)
        ≤ sqWeight d B 0 * (1 + 4 / (B : ℝ)) := hsum_w0
    _ ≤ (1 / (1 - 2 / (B : ℝ))) * (1 + 4 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hw0_le hmult_nonneg
    _ ≤ 1 + 16 / (B : ℝ) := hratio_le

private theorem eval_zero_eq_sum_sqWeight (d B : ℕ) (hB : 0 < B)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    p.eval 0 = ∑ j ∈ Finset.range (d + 1), sqWeight d B j * p.eval (sqNode B j) := by
  have hvinj : Set.InjOn (sqNode B) (Finset.range (d + 1)) := (sqNode_injective hB).injOn
  have hdeg : p.degree < (Finset.range (d + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hinterp := Lagrange.eq_interpolate hvinj hdeg
  have heval := congrArg (Polynomial.eval 0) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum] at heval
  rw [heval]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rfl

/-- Lagrange interpolation at `1 + B * j ^ 2` gives weights with `1 ≤ w 0` and total weight
`≤ 1 + 16 / B` for `8 ≤ B`. -/
theorem square_interpolation (d B : ℕ) (hB : 8 ≤ B) :
    ∃ w : ℕ → ℝ,
      1 ≤ w 0 ∧
      (∑ j ∈ Finset.range (d + 1), |w j|) ≤ 1 + 16 / (B : ℝ) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        p.eval 0 = ∑ j ∈ Finset.range (d + 1), w j * p.eval ((1 + B * j ^ 2 : ℕ) : ℝ) := by
  have hB_pos : 0 < B := by omega
  refine ⟨sqWeight d B, one_le_sqWeight_zero d B hB_pos, sum_abs_sqWeight_le d B hB, ?_⟩
  intro p hp
  exact eval_zero_eq_sum_sqWeight d B hB_pos p hp

#print axioms square_interpolation

end DirectedGap
