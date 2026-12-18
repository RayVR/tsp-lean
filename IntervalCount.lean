import Mathlib

/-!
# Counting active intervals

An integrated capacity bound controls a covered interval by the total interval
length and a sum for the selected intervals.
-/

namespace HalfCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The labels with half-open intervals that contain the specified level. -/
def activeIntervals (l r : V → ℕ) (t : ℕ) : Finset V :=
  univ.filter fun i ↦ l i ≤ t ∧ t < r i

private theorem active_inter_count_sum (l r : V → ℕ) (P : Finset V) :
    (∑ t ∈ range (∑ i, r i), ((activeIntervals l r t) ∩ P).card) =
      ∑ i ∈ P, (r i - l i) := by
  let N := ∑ i, r i
  have hrN (i : V) : r i ≤ N :=
    single_le_sum (fun j _ ↦ Nat.zero_le (r j)) (mem_univ i)
  have hone (i : V) :
      (∑ t ∈ range N, if l i ≤ t ∧ t < r i then 1 else 0) = r i - l i := by
    have hfilter : (range N).filter (fun t ↦ l i ≤ t ∧ t < r i) = Ico (l i) (r i) := by
      ext t
      simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨h.2.trans_le (hrN i), h⟩
    rw [sum_boole, hfilter, Nat.card_Ico]
    norm_num
  have hinter (t : ℕ) : (activeIntervals l r t) ∩ P =
      P.filter (fun i ↦ l i ≤ t ∧ t < r i) := by
    ext i
    simp only [activeIntervals, mem_inter, mem_filter, mem_univ, true_and]
    aesop
  simp_rw [hinter]
  simp only [card_filter, ← sum_boole]
  rw [sum_comm]
  exact sum_congr rfl fun i hi ↦ hone i

/-- Active interval capacities bound each covered range. -/
theorem interval_count (l r : V → ℕ) (P K : Finset V)
    (hcount : ∀ t : ℕ,
      2 * (((activeIntervals l r t) ∩ P).card) +
          (if (activeIntervals l r t).Nonempty then 1 else 0) ≤
        (activeIntervals l r t).card + (activeIntervals l r t ∩ K).card)
    {a b : ℕ} (hcov : ∀ t : ℕ, a ≤ t → t < b → (activeIntervals l r t).Nonempty) :
    b + 2 * (∑ i ∈ P, (r i - l i)) ≤
      a + (∑ i, (r i - l i)) + ∑ i ∈ K, (r i - l i) := by
  let N := ∑ i, r i
  let proper : ℕ → ℕ := fun t ↦
    if (activeIntervals l r t).Nonempty then 1 else 0
  have hPsum := active_inter_count_sum l r P
  have hAllsum := active_inter_count_sum l r univ
  have hKsum := active_inter_count_sum l r K
  simp only [inter_univ] at hAllsum
  have hglobal :
      2 * (∑ i ∈ P, (r i - l i)) + ∑ t ∈ range N, proper t ≤
        (∑ i, (r i - l i)) + ∑ i ∈ K, (r i - l i) := by
    have h := sum_le_sum fun t (_ : t ∈ range N) ↦ hcount t
    simp only [sum_add_distrib, ← mul_sum, proper] at h
    rw [hPsum, hAllsum, hKsum] at h
    exact h
  by_cases hab : b ≤ a
  · have hproper : 0 ≤ ∑ t ∈ range N, proper t := Nat.zero_le _
    omega
  have hab' : a < b := Nat.lt_of_not_ge hab
  have hbN : b ≤ N := by
    let t := b - 1
    have hat : a ≤ t := by dsimp [t]; omega
    have htb : t < b := by dsimp [t]; omega
    obtain ⟨i, hi⟩ := hcov t hat htb
    have hit := (mem_filter.mp hi).2
    have hirN : r i ≤ N :=
      single_le_sum (fun j _ ↦ Nat.zero_le (r j)) (mem_univ i)
    dsimp [t] at hit
    omega
  have hpoint (t : ℕ) :
      (if a ≤ t ∧ t < b then 1 else 0) ≤ proper t := by
    by_cases ht : a ≤ t ∧ t < b
    · simp [proper, ht, hcov t ht.1 ht.2]
    · simp [ht]
  have hwindow := sum_le_sum fun t (_ : t ∈ range N) ↦ hpoint t
  have hfilter : (range N).filter (fun t ↦ a ≤ t ∧ t < b) = Ico a b := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨h.2.trans_le hbN, h⟩
  rw [sum_boole, hfilter, Nat.card_Ico] at hwindow
  norm_num at hwindow
  omega

#print axioms interval_count

end HalfCuts
