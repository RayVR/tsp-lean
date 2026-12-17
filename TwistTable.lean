import SupportClosure
import Mathlib.Tactic

/-!
# Two pentagons with a twist between the rows

Each pentagon has one single vertex and four pairs of twins.
All edge weights below have denominator 36.
-/

namespace TwistedPrism
open Finset FractionalCuts HalfCuts
noncomputable section

def node (i : Fin 18) : Fin 10 :=
  ⟨5 * (i.val / 9) + (i.val % 9 + 1) / 2, by omega⟩

def units (i j : Fin 10) : ℕ :=
  let a := i.val % 5
  let b := j.val % 5
  let lo := min a b
  let hi := max a b
  if i.val / 5 = j.val / 5 then
    if lo = 0 ∧ (hi = 1 ∨ hi = 4) then 14
    else if lo = 2 ∧ hi = 3 then 7
    else if (lo = 1 ∨ lo = 3) ∧ hi = lo + 1 then 24
    else 0
  else if hi = 0 then 16
  else if (lo = 1 ∨ lo = 3) ∧ hi = lo + 1 then 5
  else 0

def point (a b : Fin 18) : ℝ := units (node a) (node b) / (36 : ℝ)

theorem symmetric (a b : Fin 18) : point a b = point b a := by
  have h : ∀ i j, units i j = units j i := by decide +kernel
  unfold point
  rw [h]

theorem diagonal (a : Fin 18) : point a a = 0 := by
  have h : ∀ i, units i i = 0 := by decide +kernel
  simp [point,h]

theorem nonnegative (a b : Fin 18) : 0 ≤ point a b := by unfold point; positivity

theorem small (a b : Fin 18) : point a b ≤ 2/3 := by
  have h : ∀ i j, units i j ≤ 24 := by decide +kernel
  have hh : (units (node a) (node b) : ℝ) ≤ 24 := by exact_mod_cast h _ _
  unfold point
  linarith

theorem rows (a : Fin 18) : ∑ b, point a b = 2 := by
  have h : ∀ i, (∑ b, units i (node b)) = 72 := by decide +kernel
  simp only [point,← sum_div,← Nat.cast_sum,h]
  norm_num

#print axioms rows
end
end TwistedPrism
