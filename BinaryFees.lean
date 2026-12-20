import SwitchPrice

/-!
# Binary bridge bound on a pentagon

Each side of a pentagon has value `0` or `1`.
A finite table gives four possible patterns for the integer margin.
For port weights `p`, the sum of `p j * bridgeCharge a j` is not more than `2 / 3` of the sum of `a`.
-/

namespace CircuitSwitch

open Finset

private def bitInt (b : Bool) : ℤ :=
  if b then 1 else 0

private def vecOfBools (b0 b1 b2 b3 b4 : Bool) : Fin 5 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4

private def sumInt (x : Fin 5 → ℤ) : ℤ :=
  x 0 + x 1 + x 2 + x 3 + x 4

private def feeInt (x : Fin 5 → ℤ) (j : Fin 5) : ℤ :=
  min (x (j + 4)) (x j)

private def priceInt (x : Fin 5 → ℤ) (j : Fin 5) (side : Bool) : ℤ :=
  if side then x (j + 1) + x (j + 3) + feeInt x j else x (j + 4) + x j + x (j + 2)

private def marginInt (x : Fin 5 → ℤ) (j : Fin 5) : ℤ :=
  2 * sumInt x -
    (2 * (priceInt x j false + priceInt x j true) -
      min (priceInt x j false) (priceInt x j true) + feeInt x j)

private abbrev GoodMargin (d : Fin 5 → ℤ) : Prop :=
  (∀ j, 0 ≤ d j) ∨
  (∃ k, ∀ j, d j = if j = k then -2 else 1) ∨
  (∃ k, ∀ j, d j = if j = k ∨ j = k + 1 then -1 else 1) ∨
  (∃ k, ∀ j, d j = if j = k ∨ j = k + 1 then 2 else -1)

private lemma marginInt_good_tuple :
    ∀ b0 b1 b2 b3 b4 : Bool,
      GoodMargin (marginInt (fun i => bitInt (vecOfBools b0 b1 b2 b3 b4 i))) := by
  decide

private lemma marginInt_good (b : Fin 5 → Bool) :
    GoodMargin (marginInt (fun i => bitInt (b i))) := by
  have hb : b = vecOfBools (b 0) (b 1) (b 2) (b 3) (b 4) := by
    funext i
    fin_cases i <;> rfl
  rw [hb]
  exact marginInt_good_tuple (b 0) (b 1) (b 2) (b 3) (b 4)

private lemma three_charge_eq (h t : ℝ) :
    3 * charge h t = 2 * (h + t) - min h t := by
  unfold charge
  rcases le_total h t with hlt | htl
  · rw [min_eq_left hlt, abs_of_nonpos (sub_nonpos.mpr hlt)]
    linarith
  · rw [min_eq_right htl, abs_of_nonneg (sub_nonneg.mpr htl)]
    linarith

private lemma margin_eq_cast (x : Fin 5 → ℤ) (a : Fin 5 → ℝ) (ha : ∀ i, a i = (x i : ℝ))
    (j : Fin 5) :
    2 * (∑ i, a i) - 3 * bridgeCharge a j = (marginInt x j : ℝ) := by
  have hsum : (∑ i, a i) = (sumInt x : ℝ) := by
    rw [Fin.sum_univ_five]
    simp only [sumInt, ha, Int.cast_add]
  have hfee : fee a j = (feeInt x j : ℝ) := by
    simp only [fee, feeInt, ha, Int.cast_min]
  have hprice (side : Bool) : price a j side = (priceInt x j side : ℝ) := by
    cases side <;> simp only [price, priceInt, hfee, ha, Bool.false_eq_true, ↓reduceIte,
      Int.cast_add]
  have hbc : 3 * bridgeCharge a j =
      2 * (price a j false + price a j true) -
        min (price a j false) (price a j true) + fee a j := by
    unfold bridgeCharge
    linarith [three_charge_eq (price a j false) (price a j true)]
  rw [hbc, hsum, hprice false, hprice true, hfee]
  simp only [marginInt, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_min, Int.cast_ofNat]

private lemma dot_nonneg (p : Fin 5 → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hmax : ∀ j, p j ≤ 1/3) (hadj : ∀ j, 1/3 ≤ p j + p (j+1) ∧ p j + p (j+1) ≤ 1/2)
    (d : Fin 5 → ℤ) (hd : GoodMargin d) :
    0 ≤ ∑ j, p j * (d j : ℝ) := by
  rcases hd with h0 | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact sum_nonneg fun j _ => mul_nonneg (hp j) (Int.cast_nonneg.mpr (h0 j))
  · have hsum : (∑ j, p j * (d j : ℝ)) = (∑ j, p j) - 3 * p k := by
      have hterm (j : Fin 5) : p j * (d j : ℝ) = p j - if j = k then 3 * p j else 0 := by
        rw [hk j]
        split_ifs <;> push_cast <;> ring
      simp only [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    linarith [hmax k]
  · have hne : k ≠ k + 1 := by
      fin_cases k <;> decide
    have hsum : (∑ j, p j * (d j : ℝ)) = (∑ j, p j) - 2 * p k - 2 * p (k + 1) := by
      have hterm (j : Fin 5) :
          p j * (d j : ℝ) = p j - (if j = k then 2 * p j else 0) -
            (if j = k + 1 then 2 * p j else 0) := by
        rw [hk j]
        by_cases h1 : j = k
        · subst h1
          simp [hne]
          ring
        · by_cases h2 : j = k + 1
          · subst h2
            simp [h1]
            ring
          · simp [h1, h2]
      simp only [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    linarith [(hadj k).2]
  · have hne : k ≠ k + 1 := by
      fin_cases k <;> decide
    have hsum : (∑ j, p j * (d j : ℝ)) = -(∑ j, p j) + 3 * p k + 3 * p (k + 1) := by
      have hterm (j : Fin 5) :
          p j * (d j : ℝ) = -p j + (if j = k then 3 * p j else 0) +
            (if j = k + 1 then 3 * p j else 0) := by
        rw [hk j]
        by_cases h1 : j = k
        · subst h1
          simp [hne]
          ring
        · by_cases h2 : j = k + 1
          · subst h2
            simp [h1]
            ring
          · simp [h1, h2]
      simp only [hterm, sum_add_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    linarith [(hadj k).1]

/-- For binary side values, the sum of `p j * bridgeCharge a j` is not more than `2 / 3` of the sum of `a`. -/
theorem binary_bridge_bound (p : Fin 5 → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hmax : ∀ j, p j ≤ 1/3) (hadj : ∀ j, 1/3 ≤ p j + p (j+1) ∧ p j + p (j+1) ≤ 1/2)
    (a : Fin 5 → ℝ) (ha : ∀ j, a j = 0 ∨ a j = 1) :
    (∑ j, p j * bridgeCharge a j) ≤ 2/3 * ∑ j, a j := by
  classical
  let b : Fin 5 → Bool := fun j => decide (a j = 1)
  have hcast : ∀ j, a j = (bitInt (b j) : ℝ) := by
    intro j
    rcases ha j with h0 | h1
    · simp [b, bitInt, h0]
    · simp [b, bitInt, h1]
  have hdot := dot_nonneg p hp ht hmax hadj _ (marginInt_good b)
  have hrewrite :
      (∑ j, p j * (marginInt (fun i => bitInt (b i)) j : ℝ)) =
        2 * (∑ j, a j) - 3 * (∑ j, p j * bridgeCharge a j) := by
    calc
      (∑ j, p j * (marginInt (fun i => bitInt (b i)) j : ℝ))
          = ∑ j, p j * (2 * (∑ i, a i) - 3 * bridgeCharge a j) :=
            sum_congr rfl fun j _ => by rw [margin_eq_cast _ a hcast j]
      _ = ∑ j, (p j * (2 * ∑ i, a i) - 3 * (p j * bridgeCharge a j)) :=
            sum_congr rfl fun j _ => by ring
      _ = (∑ j, p j) * (2 * ∑ i, a i) - 3 * (∑ j, p j * bridgeCharge a j) := by
            rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
      _ = 2 * (∑ j, a j) - 3 * (∑ j, p j * bridgeCharge a j) := by
            rw [ht, one_mul]
  linarith

#print axioms binary_bridge_bound

end CircuitSwitch
