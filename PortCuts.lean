import RepairLaw
import PathSubtour

/-!
# Port charges for a graph with two-edge cuts

The map `v` gives the vertex at a port. The map `t` exchanges the two ports of an edge.
Each set `M j` marks the ports of a matching.
A charge of two units permits the use of one end of a marked edge.
-/

namespace RailBridge.Ports

open Finset

variable {P J : Type} [DecidableEq P]

def out (A : Finset P) (v t : P → P) (f : P → Bool) : Finset P :=
  A.filter fun p => f (v p) = true ∧ f (v (t p)) = false

def varies (A : Finset P) (v : P → P) (f : P → Bool) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, f (v p) ≠ f (v q)

/-- The cut conditions use one port on each edge of the cut. -/
structure Frame (A : Finset P) (v t : P → P) (M : J → Finset P) : Prop where
  closed : ∀ p ∈ A, t p ∈ A
  inv : ∀ p ∈ A, t (t p) = p
  flip : ∀ j, ∀ p ∈ A, p ∈ M j ↔ t p ∈ M j
  touch : ∀ p ∈ A, ∃ j, p ∈ M j
  unique : ∀ j, ∀ p ∈ A, ∀ q ∈ A, p ∈ M j → q ∈ M j → v p = v q → p = q
  wide : ∀ f, varies A v f → 2 ≤ (out A v t f).card
  free : ∀ j f, (out A v t f \ M j).card ≠ 1
  triple : ∀ j f, out A v t f ⊆ M j → (out A v t f).card ≠ 3

def cost (A : Finset P) (v t : P → P) (a : P → ℕ) (z : P → P) : ℕ :=
  ∑ p ∈ A, if z (v p) = z (v (t p)) then 0 else a p

/-- A charge for all matchings and all partitions. The two root vertices use no charge. -/
structure Charge (A : Finset P) (v t : P → P) (M : J → Finset P)
    (r : P) (a : P → ℕ) : Prop where
  bound : ∀ p ∈ A, a p ≤ 2
  total : ∀ u, ∑ p ∈ A.filter (fun p => v p = u), a p ≤ 3
  root : ∀ p ∈ A, v p = v r ∨ v p = v (t r) → a p = 0
  rank : ∀ j (z : P → P), (∀ p ∈ A, p ∉ M j → z (v p) = z (v (t p))) →
    4 * ((A.image (fun p => z (v p))).card - 1) ≤ cost A v t a z

/-- Replace the two edges of a cut with an edge on one side. -/
def splice (t : P → P) (x y : P) (p : P) : P :=
  if p = x then y else if p = y then x else t p

end RailBridge.Ports
