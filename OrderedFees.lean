import SwitchPrice

/-!
# Binary rule for bridge charges

A bound on binary price vectors extends to all real price vectors.
A constant shift changes each bridge charge by `10 / 3` times that constant.
Each nonnegative vector divides into a binary part and a second part in the same order.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

noncomputable section

/-- Two price vectors put each pair of entries in the same order. -/
def SameOrder (u v : Fin 5 → ℝ) : Prop :=
  ∀ i k, (u i ≤ u k ∧ v i ≤ v k) ∨ (u k ≤ u i ∧ v k ≤ v i)

private lemma three_charge (h t : ℝ) :
    3 * charge h t = 2 * (h + t) - min h t := by
  unfold charge
  rcases le_total h t with hlt | htl
  · rw [min_eq_left hlt, abs_of_nonpos (sub_nonpos.mpr hlt)]
    linarith
  · rw [min_eq_right htl, abs_of_nonneg (sub_nonneg.mpr htl)]
    linarith

lemma charge_add_le (h₁ t₁ h₂ t₂ : ℝ) :
    charge (h₁ + h₂) (t₁ + t₂) ≤ charge h₁ t₁ + charge h₂ t₂ := by
  have h12 := three_charge (h₁ + h₂) (t₁ + t₂)
  have h1 := three_charge h₁ t₁
  have h2 := three_charge h₂ t₂
  have hm : min h₁ t₁ + min h₂ t₂ ≤ min (h₁ + h₂) (t₁ + t₂) :=
    le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))
  linarith

lemma charge_mul {c : ℝ} (hc : 0 ≤ c) (h t : ℝ) :
    charge (c * h) (c * t) = c * charge h t := by
  have h1 := three_charge (c * h) (c * t)
  have h2 := three_charge h t
  rw [← mul_min_of_nonneg h t hc] at h1
  linear_combination (h1 - c * h2) / 3

lemma charge_shift (h t c : ℝ) :
    charge (h + c) (t + c) = charge h t + c := by
  have h1 := three_charge (h + c) (t + c)
  have h2 := three_charge h t
  rw [min_add_add_right] at h1
  linarith

lemma fee_add_of_sameOrder {u v : Fin 5 → ℝ} (ho : SameOrder u v) (j : Fin 5) :
    fee (fun i => u i + v i) j = fee u j + fee v j := by
  unfold fee
  rcases ho (j + 4) j with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [min_eq_left (add_le_add hu hv), min_eq_left hu, min_eq_left hv]
  · rw [min_eq_right (add_le_add hu hv), min_eq_right hu, min_eq_right hv]

lemma price_add_of_sameOrder {u v : Fin 5 → ℝ} (ho : SameOrder u v) (j : Fin 5) (b : Bool) :
    price (fun i => u i + v i) j b = price u j b + price v j b := by
  cases b <;> simp only [price, Bool.false_eq_true, ↓reduceIte]
  · ring
  · rw [fee_add_of_sameOrder ho]
    ring

lemma bridgeCharge_add_le {u v : Fin 5 → ℝ} (ho : SameOrder u v) (j : Fin 5) :
    bridgeCharge (fun i => u i + v i) j ≤ bridgeCharge u j + bridgeCharge v j := by
  unfold bridgeCharge
  rw [price_add_of_sameOrder ho j false, price_add_of_sameOrder ho j true,
    fee_add_of_sameOrder ho j]
  linarith [charge_add_le (price u j false) (price u j true)
    (price v j false) (price v j true)]

lemma fee_mul {c : ℝ} (hc : 0 ≤ c) (s : Fin 5 → ℝ) (j : Fin 5) :
    fee (fun i => c * s i) j = c * fee s j := by
  unfold fee
  exact (mul_min_of_nonneg _ _ hc).symm

lemma price_mul {c : ℝ} (hc : 0 ≤ c) (s : Fin 5 → ℝ) (j : Fin 5) (b : Bool) :
    price (fun i => c * s i) j b = c * price s j b := by
  cases b <;> simp only [price, Bool.false_eq_true, ↓reduceIte]
  · ring
  · rw [fee_mul hc]
    ring

lemma bridgeCharge_mul {c : ℝ} (hc : 0 ≤ c) (s : Fin 5 → ℝ) (j : Fin 5) :
    bridgeCharge (fun i => c * s i) j = c * bridgeCharge s j := by
  unfold bridgeCharge
  rw [price_mul hc s j false, price_mul hc s j true, charge_mul hc, fee_mul hc]
  ring

lemma fee_shift (s : Fin 5 → ℝ) (c : ℝ) (j : Fin 5) :
    fee (fun i => s i + c) j = fee s j + c := by
  unfold fee
  exact min_add_add_right _ _ _

lemma price_shift (s : Fin 5 → ℝ) (c : ℝ) (j : Fin 5) (b : Bool) :
    price (fun i => s i + c) j b = price s j b + 3 * c := by
  cases b <;> simp only [price, Bool.false_eq_true, ↓reduceIte]
  · ring
  · rw [fee_shift]
    ring

lemma bridgeCharge_shift (s : Fin 5 → ℝ) (c : ℝ) (j : Fin 5) :
    bridgeCharge (fun i => s i + c) j = bridgeCharge s j + 10 / 3 * c := by
  unfold bridgeCharge
  rw [price_shift s c j false, price_shift s c j true, charge_shift, fee_shift]
  ring

private lemma binary_bridge_nonneg (p : Fin 5 → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h : ∀ a : Fin 5 → ℝ, (∀ j, a j = 0 ∨ a j = 1) →
      (∑ j, p j * bridgeCharge a j) ≤ 2 / 3 * ∑ j, a j)
    (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ j, p j * bridgeCharge s j) ≤ 2 / 3 * ∑ j, s j := by
  induction hn : (univ.filter fun i : Fin 5 => 0 < s i).card using Nat.strong_induction_on
    generalizing s with
  | _ n ih =>
    let P := univ.filter fun i : Fin 5 => 0 < s i
    by_cases hP : P.Nonempty
    · obtain ⟨i₀, hi₀P, hmin⟩ := Finset.exists_min_image P s hP
      let m : ℝ := s i₀
      have hm_pos : 0 < m := (mem_filter.mp hi₀P).2
      have hm_nn : 0 ≤ m := hm_pos.le
      let a : Fin 5 → ℝ := fun i => if 0 < s i then 1 else 0
      let r : Fin 5 → ℝ := fun i => s i - m * a i
      have ha : ∀ i, a i = 0 ∨ a i = 1 := by
        intro i
        by_cases hi : 0 < s i <;> simp [a, hi]
      have hr : ∀ i, 0 ≤ r i := by
        intro i
        by_cases hi : 0 < s i
        · simp only [r, a, if_pos hi, mul_one, sub_nonneg]
          exact hmin i (mem_filter.mpr ⟨mem_univ i, hi⟩)
        · simp only [r, a, if_neg hi, mul_zero, sub_zero]
          exact hs i
      have hsplit : s = fun i => r i + m * a i := by
        funext i
        simp [r]
      have ho : SameOrder r (fun i => m * a i) := by
        intro i k
        by_cases hi : 0 < s i <;> by_cases hk : 0 < s k
        · rcases le_total (r i) (r k) with hik | hki
          · exact Or.inl ⟨hik, by simp [a, hi, hk]⟩
          · exact Or.inr ⟨hki, by simp [a, hi, hk]⟩
        · have hrk : r k = 0 := by
            have hsk : s k = 0 := le_antisymm (not_lt.mp hk) (hs k)
            simp [r, a, hk, hsk]
          exact Or.inr ⟨by rw [hrk]; exact hr i, by simp [a, hi, hk, hm_nn]⟩
        · have hri : r i = 0 := by
            have hsi : s i = 0 := le_antisymm (not_lt.mp hi) (hs i)
            simp [r, a, hi, hsi]
          exact Or.inl ⟨by rw [hri]; exact hr k, by simp [a, hi, hk, hm_nn]⟩
        · have hri : r i = 0 := by
            have hsi : s i = 0 := le_antisymm (not_lt.mp hi) (hs i)
            simp [r, a, hi, hsi]
          have hrk : r k = 0 := by
            have hsk : s k = 0 := le_antisymm (not_lt.mp hk) (hs k)
            simp [r, a, hk, hsk]
          exact Or.inl ⟨by rw [hri, hrk], by simp [a, hi, hk]⟩
      let Pr := univ.filter fun i : Fin 5 => 0 < r i
      have hsub : Pr ⊂ P := by
        rw [ssubset_iff_of_subset]
        · refine ⟨i₀, hi₀P, ?_⟩
          simp [Pr, r, a, m, hm_pos]
        · intro i hi
          have hri : 0 < r i := (mem_filter.mp hi).2
          refine mem_filter.mpr ⟨mem_univ i, ?_⟩
          by_contra hsi
          simp only [r, a, if_neg hsi, mul_zero, sub_zero] at hri
          exact hsi hri
      have hlt : Pr.card < n := by
        rw [← hn]
        exact card_lt_card hsub
      have ihr := ih Pr.card hlt r hr rfl
      have iha := h a ha
      have hstep : ∀ j, p j * bridgeCharge s j ≤
          p j * bridgeCharge r j + m * (p j * bridgeCharge a j) := by
        intro j
        have hbc : bridgeCharge s j ≤ bridgeCharge r j + m * bridgeCharge a j := by
          rw [hsplit]
          calc
            bridgeCharge (fun i => r i + m * a i) j
                ≤ bridgeCharge r j + bridgeCharge (fun i => m * a i) j :=
                  bridgeCharge_add_le ho j
            _ = bridgeCharge r j + m * bridgeCharge a j := by
                  rw [bridgeCharge_mul hm_nn]
        have hmul := mul_le_mul_of_nonneg_left hbc (hp j)
        linarith
      calc
        ∑ j, p j * bridgeCharge s j
            ≤ ∑ j, (p j * bridgeCharge r j + m * (p j * bridgeCharge a j)) :=
              sum_le_sum fun j _ => hstep j
        _ = (∑ j, p j * bridgeCharge r j) + m * ∑ j, p j * bridgeCharge a j := by
              rw [sum_add_distrib, ← mul_sum]
        _ ≤ 2 / 3 * (∑ j, r j) + m * (2 / 3 * ∑ j, a j) :=
              add_le_add ihr (mul_le_mul_of_nonneg_left iha hm_nn)
        _ = 2 / 3 * ∑ j, s j := by
              rw [hsplit]
              simp only [sum_add_distrib, ← mul_sum]
              ring
    · have hzero : ∀ i, s i = 0 := by
        intro i
        by_contra hne
        have hpos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hne)
        exact hP ⟨i, mem_filter.mpr ⟨mem_univ i, hpos⟩⟩
      exact h s fun i => Or.inl (hzero i)

/-- A binary bridge bound extends to all real price vectors. -/
theorem binary_bridge_rule (p : Fin 5 → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (h : ∀ a : Fin 5 → ℝ, (∀ j, a j = 0 ∨ a j = 1) →
      (∑ j, p j * bridgeCharge a j) ≤ 2/3 * ∑ j, a j)
    (s : Fin 5 → ℝ) :
    (∑ j, p j * bridgeCharge s j) ≤ 2/3 * ∑ j, s j := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image univ s univ_nonempty
  let c : ℝ := s i₀
  let t : Fin 5 → ℝ := fun i => s i - c
  have ht_nn : ∀ i, 0 ≤ t i := fun i => sub_nonneg.mpr (hmin i (mem_univ i))
  have hs : s = fun i => t i + c := by
    funext i
    simp [t]
  have hle := binary_bridge_nonneg p hp h t ht_nn
  have hsum_s : (∑ j, s j) = (∑ j, t j) + 5 * c := by
    rw [hs, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsum_lhs : (∑ j, p j * bridgeCharge s j) =
      (∑ j, p j * bridgeCharge t j) + 10 / 3 * c := by
    calc
      ∑ j, p j * bridgeCharge s j
          = ∑ j, (p j * bridgeCharge t j + p j * (10 / 3 * c)) := by
            refine sum_congr rfl fun j _ => ?_
            rw [hs, bridgeCharge_shift, mul_add]
      _ = (∑ j, p j * bridgeCharge t j) + (∑ j, p j) * (10 / 3 * c) := by
            rw [sum_add_distrib, ← sum_mul]
      _ = (∑ j, p j * bridgeCharge t j) + 10 / 3 * c := by
            rw [ht, one_mul]
  rw [hsum_lhs, hsum_s]
  linarith

#print axioms binary_bridge_rule

end
end CircuitSwitch
