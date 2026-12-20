import TwoPort

/-!
# One open label in a graph of paired ports

A permutation gives the arcs. Each label has two ports.
At the root the two ports are different vertices. A non-root label represents a connected piece.
-/

namespace RailBridge.TwoPort
open Finset

variable {I : Type} [DecidableEq I]

def Joins (R : Equiv.Perm (I × Bool)) (r : I) (P : Finset (I × Bool)) : Prop :=
  ∀ z : I × Bool → Bool, (∀ i, i ≠ r → z (i,false) = z (i,true)) →
    (∀ p ∈ P, z p = z (R p)) → ∀ p q, z p = z q

variable [Fintype I]

/-- The two open ends have parity zero if the root belongs to D. -/
structure OpenPair (R : Equiv.Perm (I × Bool)) (r : I)
    (D : Finset I) (S H : Finset (I × Bool)) : Prop where
  parity : ∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1
  red : Joins R r (S ∪ H)
  blue : Joins R r (Sᶜ ∪ H)

/-- The signed fees control the frequency of the even response at each label. -/
def OpenPrices (R : Equiv.Perm (I × Bool)) (r : I) (B : Finset (I × Bool)) : Prop :=
  ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → ∀ u : I → ℝ,
    ∃ D S H, OpenPair R r D S H ∧
      (∑ p ∈ H, w p) + (∑ i ∈ D, u i) ≤ (∑ p ∈ B, w p) / 6 + (∑ i, u i) / 3

end RailBridge.TwoPort
