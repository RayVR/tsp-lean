import BalancedTurns
import TurnCharge
import ShortcutMix

/-!
# Oriented cut bounds

The orientation selects the side where a turn can use the cut slack.
A charge of the opposite sign goes to the residual cost of a triangle.
The cut weights use units of one half.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The center and only the center is in S. -/
def atCenter (S : Finset V) (v a b : V) : ℝ :=
  if v ∈ S ∧ a ∉ S ∧ b ∉ S then 1 else 0

/-- The difference of the two orientations of a cut turn. -/
def signTurn (S : Finset V) (v a b : V) : ℝ :=
  turn S v a b - 2 * atCenter S v a b

/-- A set has sufficient vertices for the bound on its internal turns. -/
def LargeSide (S : Finset V) : Prop := 2 ≤ S.card ∧ S ≠ univ

/-- A certificate gives the edge price as a sum of cut prices and a nonnegative residual.
The perimeter condition controls the total signed turn cost. -/
structure OrientedBound {J : Type} [Fintype J] (S : J → Finset V) (w : J → ℝ)
    (R d : V → V → ℝ) : Prop where
  large : ∀ j, LargeSide (S j)
  weights : ∀ j, 0 ≤ w j
  nonneg : ∀ a b, 0 ≤ R a b
  price : ∀ a b, d a b = R a b + (∑ j, w j * delta (S j) a b) / 2
  perimeter : ∀ v a b, a ≠ b →
    (∑ j, w j * signTurn (S j) v a b) ≤ R v a + R v b + R a b

end
end FractionalCuts
