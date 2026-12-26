import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Allocation of intact paths in a chain

At square i a mass d i must go to its two adjacent pairs i and i+1.
Pair i has capacity c i. Each unit of capacity can serve only one square.
A consecutive set of squares needs the sum of its demands.
-/

namespace RailBridge.Subdivision
open Finset

/-- The interval inequalities are necessary and sufficient. The amount x i
comes from pair i for the square to its left. Only d 0 through d (n-1)
matter. The last inequality just asserts that x n fits in pair n. -/
theorem square_chain_allocation (n : ℕ) (c d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∀ i j, i ≤ j → j ≤ n →
      (∑ k ∈ range j, d k) + (∑ k ∈ range i, c k) ≤
        (∑ k ∈ range i, d k) + (∑ k ∈ range (j+1), c k)) ↔
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ i ≤ n, 0 ≤ x i) ∧
      (∀ i < n, x (i+1) ≤ d i ∧ x i + (d i - x (i+1)) ≤ c i) ∧ x n ≤ c n := by
  let C (j : ℕ) := ∑ k ∈ range j, c k
  let D (j : ℕ) := ∑ k ∈ range j, d k
  have hc (i) : C (i+1) = C i + c i := sum_range_succ c i
  have he (i) : D (i+1) = D i + d i := sum_range_succ d i
  change (∀ i j, i ≤ j → j ≤ n → D j + C i ≤ D i + C (j+1)) ↔ _
  constructor
  · intro h
    let x : ℕ → ℝ := Nat.rec 0 (fun i a => max 0 (a + d i - c i))
    have step (i) : x (i+1) = max 0 (x i + d i - c i) := rfl
    have origin (j : ℕ) : ∃ i ≤ j, x j + C j + D i = D j + C i := by
      induction j with
      | zero => exact ⟨0, le_rfl, by simp [x, C, D]⟩
      | succ j ih =>
        rcases ih with ⟨i, hij, hi⟩
        by_cases hm : x j + d j - c j ≤ 0
        · refine ⟨j+1, le_rfl, ?_⟩
          rw [step, max_eq_left hm]
          linarith
        · refine ⟨i, Nat.le_succ_of_le hij, ?_⟩
          rw [step, max_eq_right (le_of_not_ge hm), hc, he]
          linarith
    have bound (j) (hj : j ≤ n) : x j ≤ c j := by
      obtain ⟨i, hij, hi⟩ := origin j
      linarith [hc j, h i j hij hj]
    refine ⟨x, rfl, ?_, ?_, bound n le_rfl⟩
    · rintro (_ | i) _
      · exact le_refl (0 : ℝ)
      · exact le_max_left _ _
    · intro i hi
      rw [step]
      exact ⟨max_le (hd i) (by linarith [bound i hi.le]),
        by linarith [le_max_right (0 : ℝ) (x i + d i - c i)]⟩
  · rintro ⟨x, _, hx, hs, hn⟩ i j hij hj
    have telescope : D j + C i + x i ≤ D i + C j + x j := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        rw [hc, he]
        linarith [ih (by omega), (hs k hj).2]
    have last : x j ≤ c j := by
      rcases hj.eq_or_lt with h|h
      · exact h ▸ hn
      · linarith [(hs j h).1, (hs j h).2]
    linarith [hc j, hx i (hij.trans hj)]

#print axioms square_chain_allocation

end RailBridge.Subdivision
