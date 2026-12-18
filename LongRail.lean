import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# The parity of walks on a long rail

All edges of a rail have the same parity in one walk.
Two missing edges would isolate a nonempty interval.
These facts give an upper bound on the number of walks of even parity.
-/

namespace RailBridge

open Finset

variable {J : Type} [Fintype J] {n k : ℕ}

theorem rail_minimum (a : Fin n → ℕ)
    (hpar : ∀ i j, a i % 2 = a j % 2)
    (hzero : ∀ i j, a i = 0 → a j = 0 → i = j)
    (i : Fin n) :
    (if a i % 2 = 0 then 2 * (n - 1) else n) ≤ ∑ j, a j := by
  have hsum (r : ℕ) (h : ∀ j, r ≤ a j) : n * r ≤ ∑ j, a j := by
    simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => h j)
  split
  next h =>
    by_cases hz : ∃ j, a j = 0
    · obtain ⟨j, hj⟩ := hz
      have hl (l : Fin n) (hh : l ∈ univ.erase j) : 2 ≤ a l := by
        have hp := hpar l i
        have hn : a l ≠ 0 := fun h => (mem_erase.mp hh).1 (hzero l j h hj)
        omega
      have he := sum_le_sum hl
      rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ j), card_univ,
        Fintype.card_fin, mul_comm] at he
      exact he.trans (sum_le_sum_of_subset (erase_subset j univ))
    · have he := hsum 2 (fun j => by
        have hne : a j ≠ 0 := not_exists.mp hz j
        have hp := hpar j i
        omega)
      omega
  next h =>
    have he := hsum 1 (fun j => by have hp := hpar j i; omega)
    omega

/-- A budget of four copies for each three walks gives at most one third even walks. -/
theorem even_rail_bound (hn : k + 3 ≤ n) (hj : Fintype.card J = 3 * k)
    (a : J → Fin n → ℕ)
    (hpar : ∀ j i l, a j i % 2 = a j l % 2)
    (hzero : ∀ j i l, a j i = 0 → a j l = 0 → i = l)
    (hcap : ∀ i, (∑ j, a j i) ≤ 4 * k) (s : Fin n) :
    (univ.filter fun j => a j s % 2 = 0).card ≤ k := by
  let D := univ.filter fun j => a j s % 2 = 0
  let Z := fun i => univ.filter fun j => a j i = 0
  have he (i) : D.card ≤ k + 2 * (Z i).card := by
    have h (j) : 1 + (if a j s % 2 = 0 then 1 else 0) ≤
        a j i + 2 * (if a j i = 0 then 1 else 0) := by
      have hp := hpar j s i
      split_ifs <;> omega
    have hb := sum_le_sum (s := univ) fun j _ => h j
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_boole, sum_boole,
      smul_eq_mul, mul_one, card_univ, hj] at hb
    have hc := hcap i
    simp only [Nat.cast_id] at hb
    dsimp [D, Z]
    omega
  have hall : (∑ i, (Z i).card) ≤ D.card := by
    have h (j) : (univ.filter fun i => a j i = 0).card ≤
        if a j s % 2 = 0 then 1 else 0 := by
      split
      · apply card_le_one.mpr
        exact fun i hi l hl => hzero j i l (mem_filter.mp hi).2 (mem_filter.mp hl).2
      next hn =>
        rw [filter_eq_empty_iff.mpr (fun i _ h => hn (by rw [hpar j s i, h])), card_empty]
    have hu := sum_le_sum (s := univ) fun j _ => h j
    dsimp [D,Z]
    simp only [card_filter] at hu ⊢
    rw [sum_comm] at hu
    exact hu
  change D.card ≤ k
  apply le_of_not_gt
  intro h
  have hl : n ≤ ∑ i, (Z i).card := by
    have hp (i) : 1 ≤ (Z i).card := by have := he i; omega
    simpa using sum_le_sum (s := univ) fun i _ => hp i
  have ha := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_univ, Fintype.card_fin] at ha
  have hz : k + 3 ≤ D.card := by omega
  nlinarith

#print axioms even_rail_bound

end RailBridge
