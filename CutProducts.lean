import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Products for the parity of a cut

A connected sample meets a cut at least once. Remove one sure crossing.
Each remaining independent trial with parameter t gives a factor 1 − 2t.
-/

namespace CutLaw
open Finset

variable {J : Type} {q : J → ℝ}

private theorem small_factors (s : Finset J) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i ∈ s, q i ≤ 1/2) :
    (1 + 2 * ∑ i ∈ s, q i) * (∏ i ∈ s, (1 - 2 * q i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have ht (j) (hj : j ∈ s) : q j ≤ 1/2 := h j (mem_insert_of_mem hj)
    have hp : 0 ≤ ∏ j ∈ s, (1 - 2 * q j) := prod_nonneg fun j hj => by linarith [ht j hj]
    have hk : 0 ≤ ∑ j ∈ s, q j := sum_nonneg fun j _ => hq j
    rw [← mul_assoc]
    apply le_trans _ (ih ht)
    apply mul_le_mul_of_nonneg_right _ hp
    nlinarith only [sq_nonneg (q i),mul_nonneg (hq i) hk]

private theorem factor_bound (s : Finset J) (hq : ∀ i, 0 ≤ q i) (hb : ∀ i, q i ≤ 1) :
    |∏ i ∈ s, (1 - 2 * q i)| ≤ 1 := by
  rw [abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun i _ => abs_le.mpr ?_
  constructor <;> linarith [hq i, hb i]

/-- The odd probability is at most one third of the cut mean for each mean ≥ 2. -/
theorem signed_product (s : Finset J) (hq : ∀ i, 0 ≤ q i) (hb : ∀ i, q i ≤ 1)
    (hl : 1 ≤ ∑ i ∈ s, q i) :
    (1 + ∏ i ∈ s, (1 - 2 * q i)) / 2 ≤ (1 + ∑ i ∈ s, q i) / 3 := by
  classical
  have htop (t : Finset J) := (le_abs_self _).trans (factor_bound t hq hb)
  by_cases hu : 2 ≤ ∑ i ∈ s, q i
  · linarith [htop s]
  by_cases h : ∀ i ∈ s, q i ≤ 1/2
  · have hp : 0 ≤ ∏ i ∈ s, (1 - 2 * q i) := prod_nonneg fun i hi => by linarith [h i hi]
    nlinarith only [small_factors s hq h,hl,
      mul_le_mul_of_nonneg_right hl hp]
  push_neg at h
  obtain ⟨i,hi,ha⟩ := h
  rw [← mul_prod_erase _ _ hi,← add_sum_erase _ _ hi]
  by_cases ht : ∀ j ∈ s.erase i, q j ≤ 1/2
  · have hp : 0 ≤ ∏ j ∈ s.erase i, (1 - 2 * q j) :=
      prod_nonneg fun j hj => by linarith [ht j hj]
    rw [← add_sum_erase _ _ hi] at hl
    linarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - 2 * q i ≤ 0 by linarith) hp]
  push_neg at ht
  obtain ⟨j,hj,hb'⟩ := ht
  let t := (s.erase i).erase j
  have hsum : q i + (q j + ∑ k ∈ t, q k) = ∑ k ∈ s, q k := by
    unfold t
    rw [add_sum_erase _ _ hj,add_sum_erase _ _ hi]
  have hstep : (1 - 2 * q i) * (1 - 2 * q j) ≤ q i + q j - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hb i)) (show 0 ≤ 2 * q j - 1 by linarith),
      mul_nonneg (sub_nonneg.mpr (hb j)) (show 0 ≤ 2 * q i - 1 by linarith)]
  have hprod : 0 ≤ (1 - 2 * q i) * (1 - 2 * q j) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rw [← mul_prod_erase _ _ hj,← add_sum_erase _ _ hj,← mul_assoc]
  linarith only [hsum,hu,hstep,mul_le_mul_of_nonneg_left (htop t) hprod,
    show 0 ≤ ∑ k ∈ t, q k from sum_nonneg fun k _ => hq k]

private theorem positive_three {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c ≤ r) : a * b * c ≤ (r/3)^3 := by
  have h : 4 * a * b ≤ (r - c)^2 := by
    nlinarith [sq_nonneg (a - b),mul_nonneg (by linarith : 0 ≤ r - c - (a+b))
      (by linarith : 0 ≤ r - c + (a+b))]
  nlinarith only [mul_le_mul_of_nonneg_right h hc,
    mul_nonneg (sq_nonneg (3*c - r)) (show 0 ≤ 4*r - 3*c by linarith)]

private theorem two_negative {a b c : ℝ} (ha : a ≤ 0) (hb : b ≤ 0)
    (hc : c ≤ 1) (hs : 0 ≤ a + b + c) : a * b * c ≤ 1/4 := by
  have h : a * b ≤ 1/4 := by
    nlinarith [sq_nonneg (a-b),
      mul_nonneg (show 0 ≤ 1+(a+b) by linarith) (show 0 ≤ 1-(a+b) by linarith)]
  exact (mul_le_of_le_one_right (mul_nonneg_of_nonpos_of_nonpos ha hb) hc).trans h

/-- Three factors after an observation. The conditional mean may vary by one half. -/
theorem observed_three {a b c : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hl : 0 ≤ a + b + c) (hu : a + b + c ≤ 2) :
    a * b * c ≤ 8/27 := by
  rcases le_total 0 a with h|h <;> rcases le_total 0 b with k|k <;>
    rcases le_total 0 c with l|l
  · linarith [positive_three h k l hu]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h k) l]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h k) l]
  · linarith [two_negative k l ha (by linarith)]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h k) l]
  · linarith [two_negative h l hb (by linarith)]
  · linarith [two_negative h k hc hl]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h k) l]

/-- At the original mean two, the maximum product is one twenty-seventh. -/
theorem tight_three {a b c : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hs : a + b + c = 1) : a * b * c ≤ 1/27 := by
  have hab : 0 ≤ a + b := by linarith
  have hac : 0 ≤ a + c := by linarith
  have hbc : 0 ≤ b + c := by linarith
  by_cases h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  · linarith [positive_three h.1 h.2.1 h.2.2 hs.le]
  push_neg at h
  rcases le_total 0 a with k|k
  · rcases le_total 0 b with l|l
    · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg k l) (h k l).le]
    linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos k l)
      (show 0 ≤ c by linarith)]
  linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg k
    (show 0 ≤ b by linarith)) (show 0 ≤ c by linarith)]

#print axioms signed_product
#print axioms observed_three
#print axioms tight_three
end CutLaw
