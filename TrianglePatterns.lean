import TriangleParity

/-!
# Patterns for the triangle metric

D is the set of even rails. A is the set of all ports of active triangles.
F is the set of even rails with no zero count.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [DecidableEq I]

/-- An inactive triangle has no adjacent inactive triangle.
The odd rails and the rails in F connect the active triangles. -/
structure TrianglePattern (R : Equiv.Perm (I × Bool))
    (D : Finset I) (A : Finset (I × Bool)) (F : Finset I) : Prop where
  hits : ∀ p, Hits R D p = 1 ∨ Hits R D p = 3
  rotate : ∀ p, R p ∈ A ↔ p ∈ A
  cover : ∀ i, (i,false) ∈ A ∨ (i,true) ∈ A
  odd : ∀ i, i ∉ D → (i,false) ∈ A ∧ (i,true) ∈ A
  full : ∀ i, i ∈ F → i ∈ D ∧ (i,false) ∈ A ∧ (i,true) ∈ A
  connected : ∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) →
    (∀ i, i ∉ D ∨ i ∈ F → g (i,false) = g (i,true)) →
    ∀ p ∈ A, ∀ q ∈ A, g p = g q

end RailBridge.Subdivision
