import Mathlib.Tactic

/-!
This module proves lower bounds for sequences of slot pairs with a constant difference.
Each sequence has a maximum of one empty slot.
The theorems give lower bounds for a path of `r + 1` slots and for a cycle of `r` slots.
-/

namespace DirectedGap

/-- A maximum of one index has a sum of `0`. -/
private lemma sum_zero_le_one {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (h0 : ∀ i j, A i + B i = 0 → A j + B j = 0 → i = j) :
    (∑ j : ι, if A j + B j = 0 then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  exact Finset.card_le_one.mpr fun i hi j hj =>
    h0 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- A potential function gives the change and sum bounds when `D ≠ 0`. -/
private lemma potential_of_ne_zero {ι : Type*} [Fintype ι] (A B : ι → ℕ) (D : ℤ)
    (hD : ∀ j, (A j : ℤ) - B j = D) (hD0 : D ≠ 0) :
    ∃ e : ι → ℕ,
      (∀ j k, (if A j ≠ A k then 1 else 0) ≤ e j + e k) ∧
      Fintype.card ι + 2 * ∑ j : ι, e j ≤ ∑ j : ι, (A j + B j) := by
  refine ⟨fun j => min (A j) (B j), ?_, ?_⟩
  · intro j k
    dsimp only
    have hDj := hD j
    have hDk := hD k
    split_ifs <;> omega
  · have hpt : ∀ j : ι, 1 + 2 * min (A j) (B j) ≤ A j + B j := fun j => by
      have hDj := hD j
      omega
    calc Fintype.card ι + 2 * ∑ j : ι, min (A j) (B j)
        = ∑ j : ι, (1 + 2 * min (A j) (B j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            Finset.mul_sum]
      _ ≤ ∑ j : ι, (A j + B j) := Finset.sum_le_sum fun j _ => hpt j

/-- A potential function gives the change and sum bounds when `D = 0`. -/
private lemma potential_of_eq_zero {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (hD : ∀ j, (A j : ℤ) - B j = 0)
    (h0 : ∀ i j, A i + B i = 0 → A j + B j = 0 → i = j) :
    ∃ e : ι → ℕ,
      (∀ j k, (if A j ≠ A k then 1 else 0) ≤ e j + e k) ∧
      2 * Fintype.card ι + 2 * ∑ j : ι, e j ≤ (∑ j : ι, (A j + B j)) + 4 := by
  let e : ι → ℕ := fun j => if A j = 1 then 0 else 1
  refine ⟨e, ?_, ?_⟩
  · intro j k
    dsimp only [e]
    split_ifs <;> omega
  · have hpt : ∀ j : ι, 2 + 2 * e j ≤ (A j + B j) + 4 * (if A j + B j = 0 then 1 else 0) :=
      fun j => by
        have hDj := hD j
        dsimp only [e]
        split_ifs <;> omega
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hle1 := sum_zero_le_one A B h0
    omega

/-- The path sum of adjacent pairs is less than or equal to two times the total potential. -/
private lemma sum_path_le_two_mul {r : ℕ} (e : Fin (r + 1) → ℕ) :
    ∑ i : Fin r, (e i.castSucc + e i.succ) ≤ 2 * ∑ j : Fin (r + 1), e j := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i : Fin r, e i.castSucc ≤ ∑ j : Fin (r + 1), e j := by
    rw [Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  have h2 : ∑ i : Fin r, e i.succ ≤ ∑ j : Fin (r + 1), e j := by
    rw [Fin.sum_univ_succ]
    exact Nat.le_add_left _ _
  omega

/-- The cycle sum of adjacent pairs is equal to two times the total potential. -/
private lemma sum_cyclic_eq_two_mul {r : ℕ} [NeZero r] (e : Fin r → ℕ) :
    ∑ i : Fin r, (e (i - 1) + e i) = 2 * ∑ j : Fin r, e j := by
  rw [Finset.sum_add_distrib]
  have hshift : ∑ i : Fin r, e (i - 1) = ∑ j : Fin r, e j :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin r)) e
  rw [hshift, two_mul]

/-- Lower bound for `r + 1` slots on a path with a constant difference. -/
theorem slots {r : ℕ} (A B : Fin (r + 1) → ℕ) (D : ℤ)
    (hD : ∀ j, (A j : ℤ) - B j = D)
    (h0 : ∀ i j, A i + B i = 0 → A j + B j = 0 → i = j) :
    2 * (r - 1) + (∑ i : Fin r, if A i.castSucc ≠ A i.succ then 1 else 0) ≤
      (∑ j, (A j + B j)) + (if D = 0 then 0 else r) := by
  by_cases hD0 : D = 0
  · subst hD0
    simp only [↓reduceIte, add_zero]
    rcases r with _ | r
    · simp
    · obtain ⟨e, hchg, hmass⟩ := potential_of_eq_zero A B hD h0
      rw [Fintype.card_fin] at hmass
      have hstep :
          (∑ i : Fin (r + 1), if A i.castSucc ≠ A i.succ then 1 else 0) ≤
            2 * ∑ j, e j :=
        (Finset.sum_le_sum fun i _ => hchg i.castSucc i.succ).trans (sum_path_le_two_mul e)
      omega
  · simp only [hD0, ↓reduceIte]
    obtain ⟨e, hchg, hmass⟩ := potential_of_ne_zero A B D hD hD0
    rw [Fintype.card_fin] at hmass
    have hstep :
        (∑ i : Fin r, if A i.castSucc ≠ A i.succ then 1 else 0) ≤
          2 * ∑ j : Fin (r + 1), e j :=
      (Finset.sum_le_sum fun i _ => hchg i.castSucc i.succ).trans (sum_path_le_two_mul e)
    omega

/-- Lower bound for `r` slots on a cycle with a constant difference. -/
theorem cyclic_slots {r : ℕ} [NeZero r] (A B : Fin r → ℕ) (D : ℤ)
    (hD : ∀ j, (A j : ℤ) - B j = D)
    (h0 : ∀ i j, A i + B i = 0 → A j + B j = 0 → i = j) :
    2 * (r - 1) + (∑ i : Fin r, if A (i - 1) ≠ A i then 1 else 0) ≤
      (∑ j, (A j + B j)) + r := by
  by_cases hD0 : D = 0
  · subst hD0
    by_cases hr1 : r = 1
    · subst hr1
      have hzero : (∑ i : Fin 1, if A (i - 1) ≠ A i then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Subsingleton.elim (i - 1) i]
        simp
      rw [hzero]
      omega
    · have hr2 : 2 ≤ r := by
        have hpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
        omega
      obtain ⟨e, hchg, hmass⟩ := potential_of_eq_zero A B hD h0
      rw [Fintype.card_fin] at hmass
      have hstep :
          (∑ i : Fin r, if A (i - 1) ≠ A i then 1 else 0) ≤ 2 * ∑ j : Fin r, e j := by
        rw [← sum_cyclic_eq_two_mul e]
        exact Finset.sum_le_sum fun i _ => hchg (i - 1) i
      omega
  · obtain ⟨e, hchg, hmass⟩ := potential_of_ne_zero A B D hD hD0
    rw [Fintype.card_fin] at hmass
    have hstep :
        (∑ i : Fin r, if A (i - 1) ≠ A i then 1 else 0) ≤ 2 * ∑ j : Fin r, e j := by
      rw [← sum_cyclic_eq_two_mul e]
      exact Finset.sum_le_sum fun i _ => hchg (i - 1) i
    omega

#print axioms slots
#print axioms cyclic_slots

end DirectedGap
