import ChainMass
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
This file gives lower and upper bounds for `mass`.
The sum divides into layers by subset size.
Layer 0 is positive, and each subsequent layer decreases by a minimum factor of 2.
-/

namespace ChainMass
open Finset

private noncomputable def coeffMag (n j : ℕ) : ℝ :=
  (∏ i ∈ range j, (2 * (i : ℝ) + 1)) * ∏ i ∈ range (n - j), (2 * ((i : ℝ) + 1))

private lemma coeff_eq_sign_mul_mag (n j : ℕ) :
    coeff n j = (-1 : ℝ) ^ j * coeffMag n j := by
  simp [coeff, coeffMag, mul_assoc]

private lemma coeffMag_pos (n j : ℕ) : 0 < coeffMag n j := by
  apply mul_pos
  · exact prod_pos fun i _ => by positivity
  · exact prod_pos fun i _ => by positivity

private lemma coeff_zero_eq_mag (n : ℕ) : coeff n 0 = coeffMag n 0 := by
  simp [coeff_eq_sign_mul_mag]

private lemma coeff_zero_pos (n : ℕ) : 0 < coeff n 0 := by
  rw [coeff_zero_eq_mag]
  exact coeffMag_pos n 0

private lemma coeffMag_succ (n j : ℕ) (hj : j < n) :
    coeffMag n (j + 1) * (2 * ((n - j : ℕ) : ℝ)) = coeffMag n j * (2 * (j : ℝ) + 1) := by
  unfold coeffMag
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  rw [prod_range_succ, hsub, prod_range_succ]
  push_cast
  ring

private def elemSum {A : Type} (s : Finset A) (q : A → ℕ) (j : ℕ) : ℕ :=
  ∑ u ∈ s.powersetCard j, ∏ i ∈ u, q i

private lemma elemSum_zero {A : Type} (s : Finset A) (q : A → ℕ) :
    elemSum s q 0 = 1 := by
  simp [elemSum]

private lemma elemSum_eq_zero_of_lt {A : Type} (s : Finset A) (q : A → ℕ) {j : ℕ}
    (hj : ∑ i ∈ s, q i < j) : elemSum s q j = 0 := by
  apply sum_eq_zero
  intro u hu
  rw [mem_powersetCard] at hu
  rw [prod_eq_zero_iff]
  by_contra h
  push_neg at h
  have h1 : j ≤ ∑ i ∈ u, q i := by
    calc
      j = u.card := hu.2.symm
      _ = ∑ _i ∈ u, 1 := by simp
      _ ≤ ∑ i ∈ u, q i := sum_le_sum fun i hi => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (h i hi))
  have h2 : ∑ i ∈ u, q i ≤ ∑ i ∈ s, q i := sum_le_sum_of_subset hu.1
  omega

private lemma succ_mul_elemSum_le {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ) (j : ℕ) :
    (j + 1) * elemSum s q (j + 1) ≤ (∑ i ∈ s, q i) * elemSum s q j := by
  have h1 : (j + 1) * elemSum s q (j + 1) =
      ∑ v ∈ s.powersetCard (j + 1), ∑ x ∈ v, q x * ∏ i ∈ v.erase x, q i := by
    rw [elemSum, mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [mem_powersetCard] at hv
    calc
      (j + 1) * ∏ i ∈ v, q i = v.card * ∏ i ∈ v, q i := by rw [hv.2]
      _ = ∑ _x ∈ v, ∏ i ∈ v, q i := by simp
      _ = ∑ x ∈ v, q x * ∏ i ∈ v.erase x, q i := by
        apply sum_congr rfl
        intro x hx
        exact (mul_prod_erase v q hx).symm
  have h2 : (∑ v ∈ s.powersetCard (j + 1), ∑ x ∈ v, q x * ∏ i ∈ v.erase x, q i) =
      ∑ u ∈ s.powersetCard j, ∑ x ∈ s \ u, q x * ∏ i ∈ u, q i := by
    rw [← sum_sigma (s := s.powersetCard (j + 1)) (t := fun v => v)
          (f := fun p => q p.2 * ∏ i ∈ p.1.erase p.2, q i),
        ← sum_sigma (s := s.powersetCard j) (t := fun u => s \ u)
          (f := fun p => q p.2 * ∏ i ∈ p.1, q i)]
    refine sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_sigma, mem_powersetCard] at hp
      rw [mem_sigma, mem_powersetCard, mem_sdiff]
      refine ⟨⟨Subset.trans (erase_subset _ _) hp.1.1, ?_⟩, hp.1.1 hp.2, not_mem_erase _ _⟩
      rw [card_erase_of_mem hp.2, hp.1.2]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_sigma] at hp₁ hp₂
      have hx : p₁.2 = p₂.2 := congrArg Sigma.snd heq
      have hv : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst heq
      have hfst : p₁.1 = p₂.1 := by
        rw [← insert_erase hp₁.2, ← insert_erase hp₂.2, hv, hx]
      cases p₁
      cases p₂
      simp only at hfst hx
      subst hfst
      subst hx
      rfl
    · intro p hp
      rw [mem_sigma, mem_powersetCard, mem_sdiff] at hp
      refine ⟨⟨insert p.2 p.1, p.2⟩, ?_, ?_⟩
      · rw [mem_sigma, mem_powersetCard]
        refine ⟨⟨insert_subset hp.2.1 hp.1.1, ?_⟩, mem_insert_self _ _⟩
        rw [card_insert_of_not_mem hp.2.2, hp.1.2]
      · simp [erase_insert hp.2.2]
    · intro p _
      rfl
  rw [h1, h2, elemSum, mul_sum]
  apply sum_le_sum
  intro u _
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset sdiff_subset)

private lemma mass_eq_sum_layers {A : Type} (s : Finset A) (q : A → ℕ) :
    mass s q = ∑ j ∈ range (s.card + 1), coeff s.card j * (elemSum s q j : ℝ) := by
  unfold mass
  have hmaps : ∀ u ∈ s.powerset, u.card ∈ range (s.card + 1) := by
    intro u hu
    rw [mem_range, Nat.lt_succ_iff]
    exact card_le_card (mem_powerset.mp hu)
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro j _
  have hfilt : s.powerset.filter (fun u => u.card = j) = s.powersetCard j :=
    powersetCard_eq_filter.symm
  rw [hfilt, elemSum, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [(mem_powersetCard.mp hu).2, Nat.cast_prod]

private noncomputable def layerMag {A : Type} (s : Finset A) (q : A → ℕ) (j : ℕ) : ℝ :=
  coeffMag s.card j * (elemSum s q j : ℝ)

private lemma layerMag_nonneg {A : Type} (s : Finset A) (q : A → ℕ) (j : ℕ) :
    0 ≤ layerMag s q j :=
  mul_nonneg (le_of_lt (coeffMag_pos s.card j)) (Nat.cast_nonneg _)

private lemma layerMag_zero {A : Type} (s : Finset A) (q : A → ℕ) :
    layerMag s q 0 = coeff s.card 0 := by
  simp [layerMag, elemSum_zero, coeff_zero_eq_mag]

private lemma abs_layer_eq_layerMag {A : Type} (s : Finset A) (q : A → ℕ) (j : ℕ) :
    |coeff s.card j * (elemSum s q j : ℝ)| = layerMag s q j := by
  rw [coeff_eq_sign_mul_mag, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_nonneg (layerMag_nonneg s q j)

private lemma twenty_mul_layerMag_one_le {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ)
    (hs : 10 * (∑ i ∈ s, q i) ≤ s.card) :
    20 * layerMag s q 1 ≤ layerMag s q 0 := by
  by_cases hQ : ∑ i ∈ s, q i = 0
  · have he : elemSum s q 1 = 0 := elemSum_eq_zero_of_lt s q (by omega)
    have hzero : layerMag s q 1 = 0 := by simp [layerMag, he]
    rw [hzero, mul_zero]
    exact layerMag_nonneg s q 0
  · have hn : 0 < s.card := by omega
    have hcoeff := coeffMag_succ s.card 0 hn
    simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add, mul_one] at hcoeff
    have heNat := succ_mul_elemSum_le s q 0
    simp only [zero_add, one_mul] at heNat
    have he : (elemSum s q 1 : ℝ) ≤ (∑ i ∈ s, q i : ℕ) * (elemSum s q 0 : ℝ) := by
      exact_mod_cast heNat
    have hQle : 20 * ((∑ i ∈ s, q i : ℕ) : ℝ) ≤ 2 * (s.card : ℝ) := by
      have h20 : 20 * (∑ i ∈ s, q i) ≤ 2 * s.card := by omega
      exact_mod_cast h20
    have hprod : 20 * (elemSum s q 1 : ℝ) ≤ (2 * (s.card : ℝ)) * (elemSum s q 0 : ℝ) := by
      calc
        20 * (elemSum s q 1 : ℝ)
            ≤ 20 * (((∑ i ∈ s, q i : ℕ) : ℝ) * (elemSum s q 0 : ℝ)) := by linarith
        _ = (20 * ((∑ i ∈ s, q i : ℕ) : ℝ)) * (elemSum s q 0 : ℝ) := by ring
        _ ≤ (2 * (s.card : ℝ)) * (elemSum s q 0 : ℝ) :=
          mul_le_mul_of_nonneg_right hQle (Nat.cast_nonneg _)
    calc
      20 * layerMag s q 1 = coeffMag s.card 1 * (20 * (elemSum s q 1 : ℝ)) := by
        unfold layerMag; ring
      _ ≤ coeffMag s.card 1 * ((2 * (s.card : ℝ)) * (elemSum s q 0 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (le_of_lt (coeffMag_pos s.card 1))
      _ = (coeffMag s.card 1 * (2 * (s.card : ℝ))) * (elemSum s q 0 : ℝ) := by ring
      _ = layerMag s q 0 := by rw [hcoeff]; rfl

private lemma two_mul_layerMag_succ_le {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ)
    (hs : 10 * (∑ i ∈ s, q i) ≤ s.card) (j : ℕ) :
    2 * layerMag s q (j + 1) ≤ layerMag s q j := by
  by_cases hj : ∑ i ∈ s, q i ≤ j
  · have he : elemSum s q (j + 1) = 0 := elemSum_eq_zero_of_lt s q (by omega)
    simp [layerMag, he]
    exact layerMag_nonneg s q j
  · have hjlt : j < ∑ i ∈ s, q i := by omega
    have hjn : j < s.card := by omega
    have hpos : 0 < 2 * ((s.card - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      have hsub : 0 < s.card - j := by omega
      positivity
    apply le_of_mul_le_mul_right _ hpos
    have hcoeff := coeffMag_succ s.card j hjn
    have he : ((j + 1 : ℕ) : ℝ) * (elemSum s q (j + 1) : ℝ) ≤
        ((∑ i ∈ s, q i : ℕ) : ℝ) * (elemSum s q j : ℝ) := by
      exact_mod_cast succ_mul_elemSum_le s q j
    have hcoef_le :
        2 * (2 * (j : ℝ) + 1) * ((∑ i ∈ s, q i : ℕ) : ℝ) ≤
          2 * ((s.card - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      have hcoefNat : 2 * (2 * j + 1) * (∑ i ∈ s, q i) ≤ 2 * (s.card - j) * (j + 1) := by
        have h2Q : 2 * (∑ i ∈ s, q i) ≤ s.card - j := by omega
        nlinarith
      exact_mod_cast hcoefNat
    calc
      2 * layerMag s q (j + 1) * (2 * ((s.card - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
          = 2 * (coeffMag s.card (j + 1) * (2 * ((s.card - j : ℕ) : ℝ))) *
              (((j + 1 : ℕ) : ℝ) * (elemSum s q (j + 1) : ℝ)) := by
            unfold layerMag; ring
      _ = 2 * (coeffMag s.card j * (2 * (j : ℝ) + 1)) *
            (((j + 1 : ℕ) : ℝ) * (elemSum s q (j + 1) : ℝ)) := by rw [hcoeff]
      _ ≤ 2 * (coeffMag s.card j * (2 * (j : ℝ) + 1)) *
            (((∑ i ∈ s, q i : ℕ) : ℝ) * (elemSum s q j : ℝ)) := by
          apply mul_le_mul_of_nonneg_left he
          have hc := coeffMag_pos s.card j
          positivity
      _ = (2 * (2 * (j : ℝ) + 1) * ((∑ i ∈ s, q i : ℕ) : ℝ)) * layerMag s q j := by
          unfold layerMag; ring
      _ ≤ (2 * ((s.card - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * layerMag s q j :=
          mul_le_mul_of_nonneg_right hcoef_le (layerMag_nonneg s q j)
      _ = layerMag s q j * (2 * ((s.card - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by ring

private lemma sum_le_two_mul_zero (a : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ a k)
    (hdecay : ∀ k, 2 * a (k + 1) ≤ a k) (m : ℕ) :
    ∑ k ∈ range m, a k ≤ 2 * a 0 := by
  have h : ∀ n, (∑ k ∈ range n, a k) + 2 * a n ≤ 2 * a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hd := hdecay n
      linarith
  have hm := h m
  have ha := hnonneg m
  linarith

/-- The value `mass s q` is between `9 / 10` and `11 / 10` of `coeff s.card 0`
when `10 * ∑ i ∈ s, q i ≤ s.card`. -/
theorem bounds {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ)
    (hs : 10 * (∑ i ∈ s, q i) ≤ s.card) :
    0 < coeff s.card 0 ∧
      (9 / 10 : ℝ) * coeff s.card 0 ≤ mass s q ∧
      mass s q ≤ (11 / 10 : ℝ) * coeff s.card 0 := by
  have hpos : 0 < coeff s.card 0 := coeff_zero_pos s.card
  have hdiff : mass s q - coeff s.card 0 =
      ∑ k ∈ range s.card, coeff s.card (k + 1) * (elemSum s q (k + 1) : ℝ) := by
    rw [mass_eq_sum_layers, sum_range_succ', elemSum_zero, Nat.cast_one, mul_one]
    ring
  have htail : |mass s q - coeff s.card 0| ≤ (1 / 10 : ℝ) * coeff s.card 0 := by
    calc
      |mass s q - coeff s.card 0|
          = |∑ k ∈ range s.card, coeff s.card (k + 1) * (elemSum s q (k + 1) : ℝ)| := by
            rw [hdiff]
      _ ≤ ∑ k ∈ range s.card, |coeff s.card (k + 1) * (elemSum s q (k + 1) : ℝ)| :=
            abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ range s.card, layerMag s q (k + 1) := by
            apply sum_congr rfl
            intro k _
            exact abs_layer_eq_layerMag s q (k + 1)
      _ ≤ 2 * layerMag s q 1 :=
            sum_le_two_mul_zero (fun k => layerMag s q (k + 1))
              (fun k => layerMag_nonneg s q (k + 1))
              (fun k => two_mul_layerMag_succ_le s q hs (k + 1))
              s.card
      _ ≤ (1 / 10 : ℝ) * coeff s.card 0 := by
            have h20 := twenty_mul_layerMag_one_le s q hs
            rw [layerMag_zero] at h20
            linarith
  have habs := abs_le.mp htail
  exact ⟨hpos, by linarith, by linarith⟩

#print axioms bounds

end ChainMass
