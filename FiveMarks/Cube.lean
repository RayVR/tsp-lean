import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Matrix.Notation

/-!
# Parallel truth tables

Column i gives input bit i in all rows.
Natural number operations evaluate all input rows at once.
-/

namespace RailBridge.FiveMarks
open Finset

/-- A table with n inputs has 2^n output bits. -/
def full (n : ℕ) := 2 ^ (2 ^ n) - 1

def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    let t := column n i
    if i = n then full n <<< (2 ^ n) else
      (t &&& full n) ||| (t <<< (2 ^ n))

private theorem row (n : ℕ) (z : ℕ → Bool) :
    ∃ j < 2^n, ∀ i < n, (column n i).testBit j = z i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := ih
    rw [pow_succ]
    cases he : z n
    · refine ⟨j,by omega,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · simp [column,hi.ne,full,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
          Nat.testBit_two_pow_sub_one,hj,not_le.mpr hj,h i hi]
      simp [column,Nat.testBit_shiftLeft,not_le.mpr hj,he]
    refine ⟨j+2^n,by omega,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · simp [column,hi.ne,full,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one,h i hi]
    simp [column,full,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,hj,he]

theorem index_bits {n : ℕ} (z : Fin n → Bool) :
    ∃ j < 2^n, ∀ i, (column n i.val).testBit j = z i := by
  obtain ⟨j,hj,h⟩ := row n fun i => if hi : i < n then z ⟨i,hi⟩ else false
  exact ⟨j,hj,fun i => by simpa [i.isLt] using h i i.isLt⟩

def anyBit {α : Type} (l : List α) (f : α → ℕ) :=
  l.foldr (fun x t => f x ||| t) 0

def allBits {α : Type} (n : ℕ) (l : List α) (f : α → ℕ) :=
  l.foldr (fun x t => f x &&& t) (full n)

theorem anyBit_iff {α : Type} (l : List α) (f : α → ℕ) (j : ℕ) :
    (anyBit l f).testBit j = true ↔ ∃ a ∈ l, (f a).testBit j = true := by
  induction l with
  | nil => simp [anyBit]
  | cons x l ih => simp [anyBit,Nat.testBit_or] at ih ⊢; exact or_congr Iff.rfl ih

theorem allBits_iff {α : Type} (l : List α) (f : α → ℕ) {n j : ℕ} (hj : j < 2^n) :
    (allBits n l f).testBit j = true ↔ ∀ a ∈ l, (f a).testBit j = true := by
  induction l with
  | nil => simp [allBits,full,Nat.testBit_two_pow_sub_one,hj]
  | cons x l ih => simp [allBits,Nat.testBit_and] at ih ⊢; exact fun _ => ih

end RailBridge.FiveMarks
