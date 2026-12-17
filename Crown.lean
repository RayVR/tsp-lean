import CutObjectives
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Positivity

/-!
# Crown inequalities

A cell is a position on a cycle of length 4k. The two halves of the
cycle have the same order. The second coordinate selects the half.
Opposite cells have the same first coordinate.
-/

namespace Crown
open FractionalCuts
noncomputable section

abbrev Cell (k : ℕ) := Fin (2*k) × Bool

variable {k : ℕ}

/-- The number of edges on a shortest arc of the cycle. -/
def span (a b : Cell k) : ℕ :=
  let d := Nat.dist a.1.val b.1.val
  if a.2 = b.2 then d else 2*k - d

/-- The cost on the cycle with a discount for each diameter. -/
def price (a b : Cell k) : ℝ :=
  if a.1 = b.1 then (if a.2 = b.2 then 0 else 2*(k : ℝ)-2)
  else 4*(k : ℝ)-6 + span a b

/-- The residual after removal of the cell and diameter cut prices. -/
def rest (a b : Cell k) : ℝ :=
  if a.1 = b.1 then 0 else (span a b : ℝ) - 1

/-- Each diameter has weight one. Each cycle edge has weight one half. -/
def point (a b : Cell k) : ℝ :=
  if a.1 = b.1 then (if a.2 = b.2 then 0 else 1)
  else if span a b = 1 then 1/2 else 0

def base (k : ℕ) : ℝ := 12*(k : ℝ)*(k-1)-2*k

def target (k : ℕ) : ℝ := 12*(k : ℝ)*(k-1)-2

end
end Crown
