import SixBlocks.Junctions

/-!
# Two choices at a city with four incident edges

Count the exits for an assigned pairing. Without an assignment,
put the city on the side that gives the smaller count. A pairing
can decrease this count by two only at the corresponding split.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

/-- The first bit indexes a pair. The second bit selects an end. -/
def fourEnds (x : Bool → Bool → Bool) (b : Bool) : ℕ :=
  jump (x false false) b + jump (x false true) b +
    jump (x true false) b + jump (x true true) b

def gate (s : Option Bool) (x : Bool → Bool → Bool) : ℕ :=
  match s with
  | none => min (fourEnds x false) (fourEnds x true)
  | some b => jump (x false false) (x b true) + jump (x true false) (x (!b) true)

private theorem corners_test {P : (Bool → Bool → Bool) → Prop}
    (h : ∀ a b c d : Bool, P (fun t u => if t then (if u then d else c) else if u then b else a))
    (x : Bool → Bool → Bool) : P x := by
  convert h (x false false) (x false true) (x true false) (x true true) using 1
  funext t u
  cases t <;> cases u <;> rfl

theorem gate_loss (x : Bool → Bool → Bool) (b : Bool) :
    gate none x = gate (some b) x ∨ gate none x = gate (some b) x + 2 := by
  revert b
  apply corners_test (x := x)
  decide +kernel

theorem gate_sub (s : Option Bool) (x y : Bool → Bool → Bool) :
    gate s (fun t u => x t u && y t u) + gate s (fun t u => x t u || y t u) ≤
      gate s x + gate s y := by
  apply corners_test (x := x)
  intro a b c d
  apply corners_test (x := y)
  revert a b c d
  cases s with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem gate_strict (x y : Bool → Bool → Bool) :
    gate (some false) x < gate none x → gate (some true) y < gate none y →
      gate none (fun t u => x t u && y t u) + gate none (fun t u => x t u || y t u) + 2 ≤
        gate none x + gate none y ∧
      (∃ t u, (x t u && y t u) = true) ∧ (∃ t u, (x t u || y t u) = false) := by
  apply corners_test (x := x)
  intro a b c d
  apply corners_test (x := y)
  revert a b c d
  decide +kernel

#print axioms gate_loss
#print axioms gate_sub
#print axioms gate_strict

end
end RailBridge.SixBlock
