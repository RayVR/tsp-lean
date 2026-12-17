import LaminarEven
import HalfCuts

/-!
# Distances from cuts with repetitions

The sum includes all copies of each cut. When all lengths
are even, half the length gives an integer distance.
-/

namespace HalfCuts
open Finset
variable {V : Type} [DecidableEq V]

def lengthSum (L : Multiset (Finset V)) (a b : V) : ℕ :=
  (L.map fun S => across S a b).sum

def halfDist (L : Multiset (Finset V)) (a b : V) : ℕ := lengthSum L a b / 2

@[simp] theorem lengthSum_cons (L : Multiset (Finset V)) (S : Finset V) (a b : V) :
    lengthSum (S ::ₘ L) a b = across S a b + lengthSum L a b := by
  simp [lengthSum]

end HalfCuts
