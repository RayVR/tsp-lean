import TurnWeights
import CombGap

/-!
# Equal paths with k columns

Each column has p edges of weight one. At the first and last positions,
the complete graph on the columns has degree one.
-/

namespace RegularPaths
open Finset FractionalCuts CutObjectives
noncomputable section

/-- A city has a column and a position. -/
abbrev City (k p : ℕ) := Fin k × Fin (p+1)

variable {k p : ℕ}

/-- A change of column has a cost of two steps. -/
def price (u v : City k p) : ℝ :=
  |(u.2.val : ℝ) - v.2.val| / p + if u.1 = v.1 then 0 else 2 / (p : ℝ)

/-- Unit edges in one column. -/
def vertical (i j : Fin (p+1)) : ℝ :=
  if i.val+1 = j.val ∨ j.val+1 = i.val then 1 else 0

/-- The complete graph on an end row. -/
def row (i j : Fin k) : ℝ :=
  if i = j then 0 else 1 / ((k : ℝ)-1)

/-- The fractional point on the regular paths. -/
def point (u v : City k p) : ℝ :=
  (if u.1 = v.1 then vertical u.2 v.2 else 0) +
  (if u.2 = 0 ∧ v.2 = 0 then row u.1 v.1 else 0) +
  (if u.2 = Fin.last p ∧ v.2 = Fin.last p then row u.1 v.1 else 0)

/-- The column cost of a cut. -/
def along (S : Finset (City k p)) (i : Fin k) : ℝ :=
  ∑ j : Fin p, delta S (i,j.castSucc) (i,j.succ)

/-- The row cost of a cut. -/
def across (S : Finset (City k p)) (j : Fin (p+1)) : ℝ :=
  (∑ i : Fin k, ∑ t : Fin k, delta S (i,j) (t,j) * row i t) / 2

end
end RegularPaths
