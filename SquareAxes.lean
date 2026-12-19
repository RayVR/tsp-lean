import RailOdd

/-!
# Opposite edge pairs on a square

The first coordinate selects one pair of opposite sides. The second selects the other pair.
A cut divides a square along an axis if its two shores correspond to the two values of that coordinate.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

def next (p : Bool × Bool) : Bool × Bool := (p.2, !p.1)

def axis (d : Bool) (p : Bool × Bool) : Bool := if d then p.2 else p.1

def Along (c : Bool × Bool → Bool) (d : Bool) : Prop := ∃ t : Bool, ∀ p, c p = (axis d p ^^ t)

def crosses (c : Bool × Bool → Bool) (d : Bool) : ℕ :=
  (univ.filter fun p => c p ≠ c (next p) ∧ axis d p ≠ axis d (next p)).card

variable {I V : Type}

def view (v : I × Bool × Bool → V) (f : V → Bool) (i : I) (p : Bool × Bool) : Bool := f (v (i,p))

def price [Fintype V] (x : V → V → ℝ) (f : V → Bool) : ℝ :=
  objective (fun u w => if f u ≠ f w then 1 else 0) x

/-- The specified squares are disjoint. Other fractional edges can be on no square. -/
structure Frame [Fintype V] [DecidableEq V] (v : I × Bool × Bool → V)
    (x : V → V → ℝ) : Prop where
  feasible : SubtourFeasible x
  injective : Function.Injective v
  half : ∀ i p, x (v (i,p)) (v (i,next p)) = 1 / 2

/-- The disjoint squares contain all fractional edges and only those edges. -/
structure Point [Fintype V] [DecidableEq V] (v : I × Bool × Bool → V)
    (x : V → V → ℝ) : Prop extends Frame v x where
  support : ∀ a b, 0 < x a b → x a b < 1 →
    ∃ i p, (a = v (i,p) ∧ b = v (i,next p)) ∨ (a = v (i,next p) ∧ b = v (i,p))

/-- The cut splits the two squares along axes and has total weight two. -/
def Pair [Fintype V] (v : I × Bool × Bool → V) (x : V → V → ℝ)
    (i j : I) (d e : Bool) : Prop :=
  i ≠ j ∧ ∃ f : V → Bool, price x f = 2 ∧ Along (view v f i) d ∧ Along (view v f j) e

def Partner [Fintype V] (v : I × Bool × Bool → V) (x : V → V → ℝ)
    (i j : I) : Prop := ∃ d e, Pair v x i j d e

end
end SquareAxes
