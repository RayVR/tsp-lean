import CorePayment
import PairedLeaves

/-!
# Joint bounds for the two terminal shores and the remaining cities
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [DecidableEq V]
variable {A B : Finset V} {L R K : Multiset (Finset V)} {q : V → ℕ}
    {k : ℕ} {H : Finset V} {r : V} {z : ℝ} {X : Finset V}

/-- This payment counts a majority that includes a marked vertex. -/
def markedMajority (A X : Finset V) (a b c : V) : ℝ :=
  if 2 ≤ hits A a b c ∧ 0 < hits (X ∩ A) a b c then 1 else 0

private theorem marked_error (hk : 0 < k) (hke : Even k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (hX : ∀ i ∈ X, Even (q i) ∧ ¬ k ∣ q i) (a b c : V) :
    2 * markedMajority A X a b c ≤ triError k q (lengthSum L) a b c := by
  unfold markedMajority
  split
  · rename_i h
    rw [mul_one]
    exact tip_even_charge hk hke q _ he (X ∩ A) A inter_subset_right
      (fun i hi => hX i (mem_inter.mp hi).1) hA a b c h.1 h.2
  · rw [mul_zero]
    exact triError_nonneg _ _ _ _ _ _

private theorem majority_pair_payment (hk : 0 < k) (hke : Even k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hab : Disjoint A B)
    (hA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (hB : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0)
    (hX : ∀ i ∈ X, Even (q i) ∧ ¬ k ∣ q i) (a b c : V) :
    2 * markedMajority A X a b c + 2 * markedMajority B X a b c ≤
      triError k q (lengthSum L) a b c := by
  have hd := hits_disjoint hab a b c
  by_cases h : 2 ≤ hits A a b c
  · have hz : markedMajority B X a b c = 0 := if_neg (by omega)
    rw [hz,mul_zero,add_zero]
    exact marked_error hk hke he hA hX a b c
  · have hz : markedMajority A X a b c = 0 := if_neg (by omega)
    rw [hz,mul_zero,zero_add]
    exact marked_error hk hke he hB hX a b c

/-- The two majority charges and at most two other incidences use the same budget. -/
theorem pair_payment
    (hk : 0 < k) (hke : Even k)
    (hD : ∀ i j, lengthSum L i j = across A i j + across B i j + lengthSum R i j)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hab : Disjoint A B) (hev : ∀ i ∈ A ∪ B, Even (q i))
    (hA : ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0)
    (hB : ∀ i ∈ B, ∀ j ∈ B, lengthSum L i j = 0)
    (hr : ∀ S ∈ R, r ∉ S)
    (ho : OrientedParity r (extendLeaves q A B) R K z)
    (hlen : ∀ i j, lengthSum K i j = lengthSum R i j)
    (hX : ∀ i ∈ X, Even (q i) ∧ ¬ k ∣ q i)
    (hH : ∀ i ∈ H, i ∉ A ∪ B ∧ Even (q i) ∧ ¬ k ∣ q i) (a b c : V) :
    2 * markedMajority A X a b c + 2 * markedMajority B X a b c +
      ((hits H a b c : ℝ) - contained H a b c) +
      oddCharge r (extendLeaves q A B) R a b c ≤
      triError k q (lengthSum L) a b c + major A a b c + major B a b c +
        ((if H = ∅ then 0 else K).map fun S => sends S a b c).sum := by
  have he' := extendLeaves_even hD he
  have hH' (i : V) (hi : i ∈ H) :
      Even (extendLeaves q A B i) ∧ ¬ k ∣ extendLeaves q A B i := by
    rw [extendLeaves_fixed q (hH i hi).1]
    exact (hH i hi).2
  by_cases hm : 2 ≤ hits A a b c ∨ 2 ≤ hits B a b c
  · have hp := majority_pair_payment hk hke he hab hA hB hX a b c
    have hχ : oddCharge r (extendLeaves q A B) R a b c ≤ 1 := by
      unfold oddCharge
      norm_cast
      omega
    have hm' : (1 : ℝ) ≤ major A a b c + major B a b c := by
      rw [← majorityBit_cast,← majorityBit_cast]
      norm_cast
      unfold majorityBit
      split_ifs <;> omega
    by_cases h0 : H = ∅
    · subst H
      simp [contained,hits]
      linarith
    rw [if_neg h0]
    have hpay (P : Finset V) (hP : P ⊆ A ∪ B)
        (hz : ∀ i ∈ P, ∀ j ∈ P, lengthSum L i j = 0) (hmP : 2 ≤ hits P a b c) :
        (hits H a b c : ℝ) ≤ (K.map fun S => sends S a b c).sum := by
      apply send_majority ho (fun i hi => (hH' i hi).1) a b c hmP
      · intro i hi j hj
        have hd := hD i j
        rw [hz i hi j hj] at hd
        rw [hlen]
        omega
      · intro i hi j hj
        exact marked_separation hD he hab hev hlen (hH i hi).1 (hH i hi).2.1 (hP hj)
    have hc : 0 ≤ contained H a b c := by unfold contained; split <;> norm_num
    rcases hm with hm | hm
    · linarith only [hp,hχ,hm',hc,hpay A subset_union_left hA hm]
    · linarith only [hp,hχ,hm',hc,hpay B subset_union_right hB hm]
  push_neg at hm
  have hz (P : Finset V) (hP : hits P a b c < 2) :
      markedMajority P X a b c = 0 ∧ major P a b c = 0 := by
    rw [← majorityBit_cast]
    simp [majorityBit,markedMajority,not_le.mpr hP]
  obtain ⟨h1,h2⟩ := hz A hm.1
  obtain ⟨h3,h4⟩ := hz B hm.2
  by_cases h0 : H = ∅
  · subst H
    have h := oddCharge_le_triError hk hke r _ R hr he' a b c
    rw [no_majority_error hD q k hm.1 hm.2] at h
    simpa [h1,h2,h3,h4,contained,hits] using h
  have h := core_payment hk hke ho hlen hr he' hH' a b c
  rw [no_majority_error hD q k hm.1 hm.2] at h
  simpa only [h1,h2,h3,h4,if_neg h0,mul_zero,add_zero,zero_add] using h

#print axioms pair_payment
end
end HalfCuts
