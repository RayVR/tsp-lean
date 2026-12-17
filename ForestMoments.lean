import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Forest Moments

The counts of the three path types determine the weight `N`.
The ratios of these weights give unit residual degree at each endpoint.
The component cut bounds apply to the sum of the red and blue terms.
-/

namespace ForestMoments

/-- Count weight for `p` double-red components, `q` double-blue components,
and `r` mixed components. -/
noncomputable def N (p q r : ℕ) : ℝ :=
  ((r - 1).factorial : ℝ) *
    (∏ i ∈ Finset.range p, ((r : ℝ) + 2 * (i : ℝ))) *
    (∏ j ∈ Finset.range q, ((r : ℝ) + 2 * (j : ℝ)))

/-- Conditional red edge weight for a merge that reduces `p` by one. -/
noncomputable def a (p r : ℕ) : ℝ :=
  1 / (2 * (p : ℝ) + (r : ℝ) - 2)

/-- Conditional red edge weight for a merge of two mixed components. -/
noncomputable def b (p r : ℕ) : ℝ :=
  ((r : ℝ) - 2) / (((r : ℝ) - 1) * (2 * (p : ℝ) + (r : ℝ) - 2))

/-- Red fractional mass across a cut with `i` double-red components and `s`
mixed components on one side. -/
noncomputable def red (p r i s : ℕ) : ℝ :=
  (4 * (i : ℝ) * ((p : ℝ) - (i : ℝ)) +
    2 * (i : ℝ) * ((r : ℝ) - (s : ℝ)) +
    2 * ((p : ℝ) - (i : ℝ)) * (s : ℝ)) * a p r +
  (s : ℝ) * ((r : ℝ) - (s : ℝ)) * b p r

/-- Red cut sum with `i` double-red components and `s` mixed components on one side. -/
noncomputable def redCount (p q r i s : ℕ) : ℝ :=
  (4 * (i : ℝ) * ((p : ℝ) - (i : ℝ)) +
    2 * (i : ℝ) * ((r : ℝ) - (s : ℝ)) +
    2 * ((p : ℝ) - (i : ℝ)) * (s : ℝ)) * N (p - 1) q r +
  (s : ℝ) * ((r : ℝ) - (s : ℝ)) * N p (q + 1) (r - 2)

/-- Blue cut sum with `j` double-blue components and `s` mixed components on one side. -/
noncomputable def blueCount (p q r j s : ℕ) : ℝ :=
  (4 * (j : ℝ) * ((q : ℝ) - (j : ℝ)) +
    2 * (j : ℝ) * ((r : ℝ) - (s : ℝ)) +
    2 * ((q : ℝ) - (j : ℝ)) * (s : ℝ)) * N p (q - 1) r +
  (s : ℝ) * ((r : ℝ) - (s : ℝ)) * N (p + 1) q (r - 2)

private theorem prod_pos_of_one_le (k r : ℕ) (hr : 1 ≤ r) :
    0 < ∏ i ∈ Finset.range k, ((r : ℝ) + 2 * (i : ℝ)) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact mul_pos ih (by linarith)

private theorem denom_pos_of_pos_left (p r : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    0 < 2 * (p : ℝ) + (r : ℝ) - 2 := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

private theorem denom_pos_of_three_le (p r : ℕ) (hr : 3 ≤ r) :
    0 < 2 * (p : ℝ) + (r : ℝ) - 2 := by
  have hp' : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

private theorem prod_shift_sub_two (p : ℕ) (r : ℝ) :
    (2 * (p : ℝ) + r - 2) *
      (∏ i ∈ Finset.range p, (r - 2 + 2 * (i : ℝ))) =
    (r - 2) * (∏ i ∈ Finset.range p, (r + 2 * (i : ℝ))) := by
  induction p with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep :
        (2 * ((k + 1 : ℕ) : ℝ) + r - 2) *
          ((∏ i ∈ Finset.range k, (r - 2 + 2 * (i : ℝ))) *
            (r - 2 + 2 * (k : ℝ))) =
        (r + 2 * (k : ℝ)) *
          ((2 * (k : ℝ) + r - 2) *
            (∏ i ∈ Finset.range k, (r - 2 + 2 * (i : ℝ)))) := by
      push_cast
      ring
    rw [hstep, ih]
    ring

private theorem prod_range_succ_sub_two (q : ℕ) (r : ℝ) :
    (∏ j ∈ Finset.range (q + 1), (r - 2 + 2 * (j : ℝ))) =
    (r - 2) * (∏ j ∈ Finset.range q, (r + 2 * (j : ℝ))) := by
  rw [Finset.prod_range_succ']
  have hterm :
      (∏ j ∈ Finset.range q, (r - 2 + 2 * ((j + 1 : ℕ) : ℝ))) =
      ∏ j ∈ Finset.range q, (r + 2 * (j : ℝ)) := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [hterm]
  simp [mul_comm]

private theorem factorial_sub_one_eq (r : ℕ) (hr : 3 ≤ r) :
    (((r - 1).factorial : ℕ) : ℝ) =
      ((r : ℝ) - 1) * ((r : ℝ) - 2) * (((r - 3).factorial : ℕ) : ℝ) := by
  have hnat : (r - 1).factorial = (r - 1) * (r - 2) * (r - 3).factorial := by
    have h1 : r - 1 = (r - 2) + 1 := by omega
    have h2 : r - 2 = (r - 3) + 1 := by omega
    calc
      (r - 1).factorial = ((r - 2) + 1).factorial := by rw [h1]
      _ = ((r - 2) + 1) * (r - 2).factorial := Nat.factorial_succ (r - 2)
      _ = (r - 1) * ((r - 3) + 1).factorial := by rw [← h1, h2]
      _ = (r - 1) * (((r - 3) + 1) * (r - 3).factorial) := by
        rw [Nat.factorial_succ (r - 3)]
      _ = (r - 1) * (r - 2) * (r - 3).factorial := by rw [← h2, mul_assoc]
  rw [hnat]
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
  have hc2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    rw [Nat.cast_sub hr2, Nat.cast_ofNat]
  push_cast
  rw [hc1, hc2]

/-- `N p q r` is positive for `1 ≤ r`. -/
theorem N_pos (p q r : ℕ) (hr : 1 ≤ r) : 0 < N p q r := by
  unfold N
  have hfac : (0 : ℝ) < ((r - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - 1)
  have hp : 0 < ∏ i ∈ Finset.range p, ((r : ℝ) + 2 * (i : ℝ)) :=
    prod_pos_of_one_le p r hr
  have hq : 0 < ∏ j ∈ Finset.range q, ((r : ℝ) + 2 * (j : ℝ)) :=
    prod_pos_of_one_le q r hr
  exact mul_pos (mul_pos hfac hp) hq

/-- Normalization at `p = 0` and `q = 0`. -/
theorem N_zero_zero (r : ℕ) : N 0 0 r = ((r - 1).factorial : ℝ) := by
  simp [N]

/-- Symmetry of `N` in the first two arguments. -/
theorem N_comm (p q r : ℕ) : N p q r = N q p r := by
  unfold N
  ring

/-- The weight `a p r` is positive for `3 ≤ r`. -/
theorem a_pos (p r : ℕ) (hr : 3 ≤ r) : 0 < a p r := by
  unfold a
  exact div_pos one_pos (denom_pos_of_three_le p r hr)

/-- The weight `b p r` is positive for `3 ≤ r`. -/
theorem b_pos (p r : ℕ) (hr : 3 ≤ r) : 0 < b p r := by
  unfold b
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnum : 0 < (r : ℝ) - 2 := by linarith
  have h1 : 0 < (r : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (p : ℝ) + (r : ℝ) - 2 := denom_pos_of_three_le p r hr
  exact div_pos hnum (mul_pos h1 h2)

/-- Recurrence for `N` when `p` decreases by one. -/
theorem N_pred_left (p q r : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    N (p - 1) q r = N p q r * a p r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hden : (r : ℝ) + 2 * (k : ℝ) ≠ 0 := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have ha : a k.succ r = 1 / ((r : ℝ) + 2 * (k : ℝ)) := by
    unfold a
    congr 1
    push_cast
    ring
  rw [ha]
  unfold N
  simp only [Nat.succ_sub_one]
  rw [Finset.prod_range_succ]
  field_simp [hden]
  ring

/-- Recurrence for `N` when two mixed components merge into a double-blue
component. -/
theorem N_succ_right_sub_two (p q r : ℕ) (hr : 3 ≤ r) :
    N p (q + 1) (r - 2) = N p q r * b p r := by
  have hr2 : 2 ≤ r := by omega
  have hrCast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    rw [Nat.cast_sub hr2, Nat.cast_ofNat]
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : 2 * (p : ℝ) + (r : ℝ) - 2 ≠ 0 :=
    ne_of_gt (denom_pos_of_three_le p r hr)
  have hfac := factorial_sub_one_eq r hr
  have hprodP := prod_shift_sub_two p (r : ℝ)
  have hprodQ := prod_range_succ_sub_two q (r : ℝ)
  have hsub : r - 2 - 1 = r - 3 := by omega
  unfold N b
  rw [hsub, hrCast, hprodQ, hfac]
  field_simp [hden1, hden2]
  have hmul :
      (((r - 3).factorial : ℕ) : ℝ) *
        (∏ i ∈ Finset.range p, ((r : ℝ) - 2 + 2 * (i : ℝ))) *
        (((r : ℝ) - 2) * ∏ j ∈ Finset.range q, ((r : ℝ) + 2 * (j : ℝ))) *
        (((r : ℝ) - 1) * (2 * (p : ℝ) + (r : ℝ) - 2)) =
      (((r - 3).factorial : ℕ) : ℝ) *
        ((r : ℝ) - 1) * ((r : ℝ) - 2) *
        ((2 * (p : ℝ) + (r : ℝ) - 2) *
          (∏ i ∈ Finset.range p, ((r : ℝ) - 2 + 2 * (i : ℝ)))) *
        (∏ j ∈ Finset.range q, ((r : ℝ) + 2 * (j : ℝ))) := by
    ring
  rw [hmul, hprodP]
  ring

/-- Symmetric recurrence for `N` when `q` decreases by one. -/
theorem N_pred_right (p q r : ℕ) (hq : 0 < q) (hr : 1 ≤ r) :
    N p (q - 1) r = N p q r * a q r := by
  rw [N_comm p (q - 1) r, N_comm p q r]
  exact N_pred_left q p r hq hr

/-- Symmetric recurrence for `N` when two mixed components merge into a
double-red component. -/
theorem N_succ_left_sub_two (p q r : ℕ) (hr : 3 ≤ r) :
    N (p + 1) q (r - 2) = N p q r * b q r := by
  rw [N_comm (p + 1) q (r - 2), N_comm p q r]
  exact N_succ_right_sub_two q p r hr

/-- Residual degree of a red endpoint on a double-red component. -/
theorem red_double_degree (p r : ℕ) (hr : 3 ≤ r) :
    (2 * (p : ℝ) + (r : ℝ) - 2) * a p r = 1 := by
  have hden : 2 * (p : ℝ) + (r : ℝ) - 2 ≠ 0 :=
    ne_of_gt (denom_pos_of_three_le p r hr)
  unfold a
  field_simp [hden]

/-- Residual degree of a red endpoint on a mixed component. -/
theorem red_mixed_degree (p r : ℕ) (hr : 3 ≤ r) :
    2 * (p : ℝ) * a p r + ((r : ℝ) - 1) * b p r = 1 := by
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : 2 * (p : ℝ) + (r : ℝ) - 2 ≠ 0 :=
    ne_of_gt (denom_pos_of_three_le p r hr)
  unfold a b
  field_simp [hden1, hden2]
  ring

/-- Count-level degree of a red endpoint on a double-red component. -/
theorem red_double_degree_count (p q r : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    (2 * ((p - 1 : ℕ) : ℝ) + (r : ℝ)) * N (p - 1) q r = N p q r := by
  rw [N_pred_left p q r hp hr]
  have hp1 : 1 ≤ p := hp
  have hpCast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hden : 2 * (p : ℝ) + (r : ℝ) - 2 ≠ 0 :=
    ne_of_gt (denom_pos_of_pos_left p r hp hr)
  unfold a
  rw [hpCast]
  field_simp [hden]
  ring

/-- Count-level degree of a red endpoint on a mixed component. -/
theorem red_mixed_degree_count (p q r : ℕ) (hr : 3 ≤ r) :
    2 * (p : ℝ) * N (p - 1) q r + ((r : ℝ) - 1) * N p (q + 1) (r - 2) =
      N p q r := by
  rw [N_succ_right_sub_two p q r hr]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hdeg := red_mixed_degree 0 r hr
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hdeg ⊢
    calc
      ((r : ℝ) - 1) * (N 0 q r * b 0 r) = N 0 q r * (((r : ℝ) - 1) * b 0 r) := by
        ring
      _ = N 0 q r * 1 := by rw [hdeg]
      _ = N 0 q r := by ring
  · rw [N_pred_left p q r hp (by omega)]
    calc
      2 * (p : ℝ) * (N p q r * a p r) + ((r : ℝ) - 1) * (N p q r * b p r) =
          N p q r * (2 * (p : ℝ) * a p r + ((r : ℝ) - 1) * b p r) := by ring
      _ = N p q r * 1 := by rw [red_mixed_degree p r hr]
      _ = N p q r := by ring

/-- Count-level degree of a blue endpoint on a double-blue component. -/
theorem blue_double_degree_count (p q r : ℕ) (hq : 0 < q) (hr : 1 ≤ r) :
    (2 * ((q - 1 : ℕ) : ℝ) + (r : ℝ)) * N p (q - 1) r = N p q r := by
  rw [N_comm p (q - 1) r, N_comm p q r]
  exact red_double_degree_count q p r hq hr

/-- Count-level degree of a blue endpoint on a mixed component. -/
theorem blue_mixed_degree_count (p q r : ℕ) (hr : 3 ≤ r) :
    2 * (q : ℝ) * N p (q - 1) r + ((r : ℝ) - 1) * N (p + 1) q (r - 2) =
      N p q r := by
  rw [N_comm p (q - 1) r, N_comm (p + 1) q (r - 2), N_comm p q r]
  exact red_mixed_degree_count q p r hr

/-- Nonnegativity of the red cut mass. -/
theorem red_nonneg (p r i s : ℕ) (hi : i ≤ p) (hs : s ≤ r) (hr : 3 ≤ r) :
    0 ≤ red p r i s := by
  unfold red
  have ha : 0 ≤ a p r := le_of_lt (a_pos p r hr)
  have hb : 0 ≤ b p r := le_of_lt (b_pos p r hr)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hpi : (0 : ℝ) ≤ (p : ℝ) - (i : ℝ) := by
    have : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast hi
    linarith
  have hrs : (0 : ℝ) ≤ (r : ℝ) - (s : ℝ) := by
    have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs
    linarith
  have hc1 :
      0 ≤ 4 * (i : ℝ) * ((p : ℝ) - (i : ℝ)) +
        2 * (i : ℝ) * ((r : ℝ) - (s : ℝ)) +
        2 * ((p : ℝ) - (i : ℝ)) * (s : ℝ) := by
    nlinarith
  have hc2 : 0 ≤ (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by nlinarith
  nlinarith

/-- Complement identity for the red cut mass. -/
theorem red_complement (p r i s : ℕ) (hi : i ≤ p) (hs : s ≤ r) :
    red p r (p - i) (r - s) = red p r i s := by
  unfold red
  rw [Nat.cast_sub hi, Nat.cast_sub hs]
  ring

/-- Lower bound `1 ≤ red p r i s` when a cut splits the mixed components. -/
theorem red_ge_one_of_mixed_split (p r i s : ℕ)
    (hi : i ≤ p) (hs0 : 0 < s) (hsr : s < r) (hr : 3 ≤ r) :
    1 ≤ red p r i s := by
  have ha : 0 ≤ a p r := le_of_lt (a_pos p r hr)
  have hb : 0 ≤ b p r := le_of_lt (b_pos p r hr)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hpi : (0 : ℝ) ≤ (p : ℝ) - (i : ℝ) := by
    have : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast hi
    linarith
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
  have hrs1 : (1 : ℝ) ≤ (r : ℝ) - (s : ℝ) := by
    have : (s : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hsr
    linarith
  have hmix : (r : ℝ) - 1 ≤ (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by
    have hprod : 0 ≤ ((s : ℝ) - 1) * ((r : ℝ) - (s : ℝ) - 1) := by nlinarith
    linarith
  have hmid :
      2 * (p : ℝ) ≤
        4 * (i : ℝ) * ((p : ℝ) - (i : ℝ)) +
          2 * (i : ℝ) * ((r : ℝ) - (s : ℝ)) +
          2 * ((p : ℝ) - (i : ℝ)) * (s : ℝ) := by
    nlinarith
  have hdeg := red_mixed_degree p r hr
  unfold red
  nlinarith

/-- Lower bound `2 ≤ red p r i 0` when a side holds no mixed components and
one or more double-red components. -/
theorem red_ge_two_of_zero_mixed (p r i : ℕ)
    (hi0 : 0 < i) (hip : i ≤ p) (hr : 3 ≤ r) :
    2 ≤ red p r i 0 := by
  have ha : 0 ≤ a p r := le_of_lt (a_pos p r hr)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have hpi : (0 : ℝ) ≤ (p : ℝ) - (i : ℝ) := by
    have : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast hip
    linarith
  have hr2 : (1 : ℝ) ≤ (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmargin : 0 ≤ ((i : ℝ) - 1) * (2 * ((p : ℝ) - (i : ℝ)) + (r : ℝ) - 2) := by
    nlinarith
  have hcoef :
      2 * (2 * (p : ℝ) + (r : ℝ) - 2) ≤
        4 * (i : ℝ) * ((p : ℝ) - (i : ℝ)) + 2 * (i : ℝ) * (r : ℝ) := by
    linarith
  have hdeg := red_double_degree p r hr
  unfold red
  simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero, zero_mul]
  nlinarith

/-- The total mass across each proper component cut is `2` or more. -/
theorem cut_ge_two (p q r i j s : ℕ)
    (hi : i ≤ p) (hj : j ≤ q) (hs : s ≤ r) (hr : 3 ≤ r)
    (hne : 0 < i + j + s) (hproper : i + j + s < p + q + r) :
    2 ≤ red p r i s + red q r j s := by
  by_cases hs0 : s = 0
  · subst hs0
    by_cases hi0 : 0 < i
    · have h1 := red_ge_two_of_zero_mixed p r i hi0 hi hr
      have h2 := red_nonneg q r j 0 hj (Nat.zero_le r) hr
      linarith
    · have hj0 : 0 < j := by omega
      have h1 := red_nonneg p r i 0 hi (Nat.zero_le r) hr
      have h2 := red_ge_two_of_zero_mixed q r j hj0 hj hr
      linarith
  · by_cases hsr : s = r
    · subst s
      rw [← red_complement p r i r hi le_rfl,
          ← red_complement q r j r hj le_rfl,
          Nat.sub_self]
      by_cases hip : i < p
      · have hpi0 : 0 < p - i := by omega
        have h1 := red_ge_two_of_zero_mixed p r (p - i) hpi0 (Nat.sub_le p i) hr
        have h2 := red_nonneg q r (q - j) 0 (Nat.sub_le q j) (Nat.zero_le r) hr
        linarith
      · have hjq : j < q := by omega
        have hqj0 : 0 < q - j := by omega
        have h1 := red_nonneg p r (p - i) 0 (Nat.sub_le p i) (Nat.zero_le r) hr
        have h2 := red_ge_two_of_zero_mixed q r (q - j) hqj0 (Nat.sub_le q j) hr
        linarith
    · have hspos : 0 < s := by omega
      have hslt : s < r := by omega
      have h1 := red_ge_one_of_mixed_split p r i s hi hspos hslt hr
      have h2 := red_ge_one_of_mixed_split q r j s hj hspos hslt hr
      linarith

/-- Count-level red crossing sum equals `N p q r * red p r i s`. -/
theorem redCount_eq (p q r i s : ℕ) (hi : i ≤ p) (hr : 3 ≤ r) :
    redCount p q r i s = N p q r * red p r i s := by
  unfold redCount red
  rw [N_succ_right_sub_two p q r hr]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp
    ring
  · rw [N_pred_left p q r hp (by omega)]
    ring

/-- Count-level blue crossing sum equals `N p q r * red q r j s`. -/
theorem blueCount_eq (p q r j s : ℕ) (hj : j ≤ q) (hr : 3 ≤ r) :
    blueCount p q r j s = N p q r * red q r j s := by
  have hsym : blueCount p q r j s = redCount q p r j s := by
    unfold blueCount redCount
    rw [N_comm p (q - 1) r, N_comm (p + 1) q (r - 2)]
  rw [hsym, redCount_eq q p r j s hj hr, N_comm q p r]

/-- Normalized crossing count equals the sum of red and blue cut masses. -/
theorem cutCount_div_eq (p q r i j s : ℕ)
    (hi : i ≤ p) (hj : j ≤ q) (hr : 3 ≤ r) :
    (redCount p q r i s + blueCount p q r j s) / N p q r =
      red p r i s + red q r j s := by
  have hN : N p q r ≠ 0 := ne_of_gt (N_pos p q r (by omega))
  rw [redCount_eq p q r i s hi hr, blueCount_eq p q r j s hj hr]
  field_simp [hN]
  ring

/-- The subtour inequality holds for each proper component cut. -/
theorem cutCount_ge_two_mul_N (p q r i j s : ℕ)
    (hi : i ≤ p) (hj : j ≤ q) (hs : s ≤ r) (hr : 3 ≤ r)
    (hne : 0 < i + j + s) (hproper : i + j + s < p + q + r) :
    2 * N p q r ≤ redCount p q r i s + blueCount p q r j s := by
  rw [redCount_eq p q r i s hi hr, blueCount_eq p q r j s hj hr]
  have hN : 0 ≤ N p q r := le_of_lt (N_pos p q r (by omega))
  have hcut := cut_ge_two p q r i j s hi hj hs hr hne hproper
  nlinarith

/-- Exact red cut mass of one double-red component. -/
theorem red_singleton_double (p r : ℕ) (hr : 3 ≤ r) :
    red p r 1 0 = 2 := by
  unfold red
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_zero, add_zero, zero_mul]
  have hdeg := red_double_degree p r hr
  calc
    (4 * 1 * ((p : ℝ) - 1) + 2 * 1 * (r : ℝ)) * a p r =
        2 * ((2 * (p : ℝ) + (r : ℝ) - 2) * a p r) := by ring
    _ = 2 * 1 := by rw [hdeg]
    _ = 2 := by ring

/-- Exact red cut mass of one mixed component. -/
theorem red_singleton_mixed (p r : ℕ) (hr : 3 ≤ r) :
    red p r 0 1 = 1 := by
  have hdeg := red_mixed_degree p r hr
  unfold red
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, mul_zero, zero_mul, zero_add,
    mul_one, one_mul]
  exact hdeg

/-- Exact count-level boundary sum of one double-red component. -/
theorem double_red_component_cutCount (p q r : ℕ) (hp : 1 ≤ p) (hr : 3 ≤ r) :
    redCount p q r 1 0 + blueCount p q r 0 0 = 2 * N p q r := by
  rw [redCount_eq p q r 1 0 hp hr, blueCount_eq p q r 0 0 (Nat.zero_le q) hr,
      red_singleton_double p r hr]
  have h0 : red q r 0 0 = 0 := by simp [red]
  rw [h0]
  ring

/-- Exact count-level boundary sum of one double-blue component. -/
theorem double_blue_component_cutCount (p q r : ℕ) (hq : 1 ≤ q) (hr : 3 ≤ r) :
    redCount p q r 0 0 + blueCount p q r 1 0 = 2 * N p q r := by
  rw [redCount_eq p q r 0 0 (Nat.zero_le p) hr, blueCount_eq p q r 1 0 hq hr,
      red_singleton_double q r hr]
  have h0 : red p r 0 0 = 0 := by simp [red]
  rw [h0]
  ring

/-- Exact count-level boundary sum of one mixed component. -/
theorem mixed_component_cutCount (p q r : ℕ) (hr : 3 ≤ r) :
    redCount p q r 0 1 + blueCount p q r 0 1 = 2 * N p q r := by
  rw [redCount_eq p q r 0 1 (Nat.zero_le p) hr,
      blueCount_eq p q r 0 1 (Nat.zero_le q) hr,
      red_singleton_mixed p r hr, red_singleton_mixed q r hr]
  ring

end ForestMoments

#print axioms ForestMoments.N_pos
#print axioms ForestMoments.N_zero_zero
#print axioms ForestMoments.N_comm
#print axioms ForestMoments.a_pos
#print axioms ForestMoments.b_pos
#print axioms ForestMoments.N_pred_left
#print axioms ForestMoments.N_succ_right_sub_two
#print axioms ForestMoments.N_pred_right
#print axioms ForestMoments.N_succ_left_sub_two
#print axioms ForestMoments.red_double_degree
#print axioms ForestMoments.red_mixed_degree
#print axioms ForestMoments.red_double_degree_count
#print axioms ForestMoments.red_mixed_degree_count
#print axioms ForestMoments.blue_double_degree_count
#print axioms ForestMoments.blue_mixed_degree_count
#print axioms ForestMoments.red_nonneg
#print axioms ForestMoments.red_complement
#print axioms ForestMoments.red_ge_one_of_mixed_split
#print axioms ForestMoments.red_ge_two_of_zero_mixed
#print axioms ForestMoments.cut_ge_two
#print axioms ForestMoments.redCount_eq
#print axioms ForestMoments.blueCount_eq
#print axioms ForestMoments.cutCount_div_eq
#print axioms ForestMoments.cutCount_ge_two_mul_N
#print axioms ForestMoments.red_singleton_double
#print axioms ForestMoments.red_singleton_mixed
#print axioms ForestMoments.double_red_component_cutCount
#print axioms ForestMoments.double_blue_component_cutCount
#print axioms ForestMoments.mixed_component_cutCount
