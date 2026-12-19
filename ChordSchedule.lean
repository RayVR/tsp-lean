import RailWalkBudget

/-!
# Parity schedule for chord lifts

Each inner side can occur in at most two thirds of the walks.
Each walk uses the chord and one or two inner sides.
-/

namespace ChordLift

open Finset

private theorem schedule_le {k : ℕ} (a b : Fin (3 * k) → ℕ)
    (ha : ∑ j, a j ≤ 2 * k)
    (hd : 2 * k ≤ (univ.filter fun j => a j % 2 ≠ b j % 2).card)
    (hcd : (univ.filter fun j => a j % 2 = 0 ∧ b j % 2 = 1).card ≤
      (univ.filter fun j => a j % 2 = 1 ∧ b j % 2 = 0).card) :
    ∃ l r t : Fin (3 * k) → ℕ,
      (∀ j, 0 < t j) ∧ (∀ j, 0 < l j + r j) ∧
      (∀ j, Even (a j + l j + t j)) ∧ (∀ j, Even (b j + r j + t j)) ∧
      (∑ j, l j) ≤ 2 * k ∧ (∑ j, r j) ≤ 2 * k ∧ (∑ j, t j) ≤ 4 * k := by
  let A11 := univ.filter fun j => a j % 2 = 1 ∧ b j % 2 = 1
  let A01 := univ.filter fun j => a j % 2 = 0 ∧ b j % 2 = 1
  let A10 := univ.filter fun j => a j % 2 = 1 ∧ b j % 2 = 0
  change A01.card ≤ A10.card at hcd
  have h11_01 : Disjoint A11 A01 := disjoint_filter.2 fun _ _ h1 h2 => by omega
  have h11_10 : Disjoint A11 A10 := disjoint_filter.2 fun _ _ h1 h2 => by omega
  have h01_10 : Disjoint A01 A10 := disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hdiff : 2 * k ≤ A01.card + A10.card := by
    have heq : (univ.filter fun j => a j % 2 ≠ b j % 2) = A01 ∪ A10 := by
      ext j; simp [A01, A10]; omega
    rwa [heq, card_union_of_disjoint h01_10] at hd
  have hodd : A11.card + A10.card ≤ 2 * k := by
    have heq : A11 ∪ A10 = univ.filter fun j => a j % 2 = 1 := by
      ext j; simp [A11, A10]; omega
    rw [← card_union_of_disjoint h11_10, heq, card_filter]
    exact (sum_le_sum fun j _ => by split_ifs <;> omega).trans ha
  have htot : A11.card + A01.card + A10.card ≤ 3 * k := by
    have hdisj : Disjoint (A11 ∪ A01) A10 := disjoint_union_left.2 ⟨h11_10, h01_10⟩
    rw [← card_union_of_disjoint h11_01, ← card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using card_le_univ (A11 ∪ A01 ∪ A10)
  obtain ⟨S, hS, hScard⟩ :=
    Finset.exists_subset_card_eq (show k - A01.card ≤ A10.card by omega)
  have h01_S : Disjoint A01 S := h01_10.mono_right hS
  have h11_S : Disjoint A11 S := h11_10.mono_right hS
  have hsum01 (U : Finset (Fin (3 * k))) :
      (∑ j : Fin (3 * k), if j ∈ U then 0 else 1) + U.card = 3 * k := by
    have h1 := sum_congr (s₁ := (univ : Finset (Fin (3 * k)))) rfl fun j _ =>
      show (if j ∈ U then 0 else 1) + (if j ∈ U then 1 else 0) = 1 by split_ifs <;> rfl
    simpa [sum_add_distrib, sum_boole, card_univ, Fintype.card_fin] using h1
  have hsum21 (U : Finset (Fin (3 * k))) :
      (∑ j : Fin (3 * k), if j ∈ U then 2 else 1) = 3 * k + U.card := by
    have h1 := sum_congr (s₁ := (univ : Finset (Fin (3 * k)))) rfl fun j _ =>
      show (if j ∈ U then 2 else 1) = 1 + (if j ∈ U then 1 else 0) by split_ifs <;> rfl
    simpa [sum_add_distrib, sum_boole, card_univ, Fintype.card_fin] using h1
  refine ⟨fun j => if j ∈ A10 \ S then 0 else 1,
    fun j => if j ∈ A01 ∪ S then 0 else 1,
    fun j => if j ∈ A11 ∪ S then 2 else 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> omega
  · intro j
    by_cases hj : j ∈ S
    · simp [hj]
    · by_cases h10 : j ∈ A10
      · have h01 : j ∉ A01 := disjoint_right.1 h01_10 h10
        simp [hj, h10, h01]
      · simp [h10]
  · intro j
    rw [Nat.even_iff]
    by_cases hj : j ∈ S
    · have := (mem_filter.1 (hS hj)).2
      simp only [mem_sdiff, mem_union, hj, not_true_eq_false, and_false, or_true, ↓reduceIte]
      omega
    · simp only [mem_sdiff, mem_union, hj, not_false_eq_true, and_true, or_false,
        A10, A11, mem_filter, mem_univ, true_and]
      split_ifs <;> omega
  · intro j
    rw [Nat.even_iff]
    by_cases hj : j ∈ S
    · have := (mem_filter.1 (hS hj)).2
      simp only [mem_union, hj, or_true, ↓reduceIte]
      omega
    · simp only [mem_union, hj, or_false, A01, A11, mem_filter, mem_univ, true_and]
      split_ifs <;> omega
  · dsimp only; have h := hsum01 (A10 \ S); rw [card_sdiff hS] at h; omega
  · dsimp only; have h := hsum01 (A01 ∪ S); rw [card_union_of_disjoint h01_S] at h; omega
  · dsimp only; rw [hsum21 (A11 ∪ S), card_union_of_disjoint h11_S]; omega

/-- Select the inner sides and the chord multiplicities without a change to the outer sides. -/
theorem schedule {k : ℕ} (a b : Fin (3 * k) → ℕ)
    (ha : ∑ j, a j ≤ 2 * k) (hb : ∑ j, b j ≤ 2 * k)
    (hd : 2 * k ≤ (univ.filter fun j => a j % 2 ≠ b j % 2).card) :
    ∃ l r t : Fin (3 * k) → ℕ,
      (∀ j, 0 < t j) ∧ (∀ j, 0 < l j + r j) ∧
      (∀ j, Even (a j + l j + t j)) ∧ (∀ j, Even (b j + r j + t j)) ∧
      (∑ j, l j) ≤ 2 * k ∧ (∑ j, r j) ≤ 2 * k ∧ (∑ j, t j) ≤ 4 * k := by
  by_cases h : (univ.filter fun j => a j % 2 = 0 ∧ b j % 2 = 1).card ≤
      (univ.filter fun j => a j % 2 = 1 ∧ b j % 2 = 0).card
  · exact schedule_le a b ha hd h
  · have hd' : 2 * k ≤ (univ.filter fun j => b j % 2 ≠ a j % 2).card := by
      simpa [ne_comm] using hd
    have h' : (univ.filter fun j => b j % 2 = 0 ∧ a j % 2 = 1).card ≤
        (univ.filter fun j => b j % 2 = 1 ∧ a j % 2 = 0).card := by
      simpa [and_comm] using Nat.le_of_not_ge h
    obtain ⟨l, r, t, ht, hlr, hbl, har, hl, hr, hts⟩ := schedule_le b a hb hd' h'
    exact ⟨r, l, t, ht, fun j => by simpa [add_comm] using hlr j, har, hbl, hr, hl, hts⟩

#print axioms schedule

end ChordLift
