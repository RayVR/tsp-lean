import ColorTour
import FactorCuts

/-!
# Complementary colors on a shore with two terminals

A Boolean value gives the parity at the two terminals.
The degrees are odd for `false` and even for `true`.
Each color must connect the shore after repairs, without external edges.
-/

namespace RailBridge.TwoPort
open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]

structure Response (g : E → V × V) (a : Bool → V) (t : Bool) (S H : Finset E) : Prop where
  red : Connected g (S ∪ H)
  blue : Connected g (Sᶜ ∪ H)
  parity : ∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) =
    if t then 0 else f (a false) + f (a true)

/-- Charge only edges in B. Use the odd response with probability two thirds. -/
structure Piece (g : E → V × V) (a : Bool → V) (B : Finset E) : Prop where
  even : EvenState g univ
  price : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
    ∃ S H : Bool → Finset E, (∀ t, Response g a t (S t) (H t)) ∧
      2 * ((∑ e ∈ H true, w e) + 2 * ∑ e ∈ H false, w e) ≤ ∑ e ∈ B, w e

end RailBridge.TwoPort
