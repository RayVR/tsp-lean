import CapDeletion
import MarkedAtoms

/-!
# A perfect matching can contain a six-edge cut

The port cycles have lengths five and eleven.
One matching disconnects three labels from the other five.
Three other matchings give an exact split cover.
-/

namespace RailBridge.Subdivision.LineCore.CapChoice
open Finset RailBridge.Paired
noncomputable section
abbrev Port := Fin 8 × Bool

def R : Equiv.Perm Port where
  toFun p := if p.2 then ![(2,false),(7,true),(3,true),(6,false),(5,true),(2,true),(4,true),(6,true)] p.1
    else ![(3,false),(4,false),(1,true),(1,false),(7,false),(0,true),(5,false),(0,false)] p.1
  invFun p := if p.2 then ![(5,false),(2,false),(5,true),(2,true),(6,true),(4,true),(7,true),(1,true)] p.1
    else ![(7,false),(3,false),(0,true),(0,false),(1,false),(6,false),(3,true),(4,false)] p.1
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def retained : Finset Port := {(2,false),(3,false),(3,true),(5,false),(5,true),(7,false),(7,true)}ᶜ

def rows (j : Fin 3) : Finset Port :=
  ![{(0,false),(1,false),(2,false),(2,true),(4,true),(5,false)}ᶜ,
    {(0,true),(5,true),(6,false),(7,false),(7,true)}ᶜ,
    {(1,true),(3,false),(3,true),(4,false),(6,true)}ᶜ] j

theorem strict :
    (∀ p, p.1 ≠ (R p).1) ∧
    (∀ p, (R ^ 5) p = p ∨ (R ^ 11) p = p) ∧
    (∀ f : Fin 8 → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : Port => f p.1 ≠ f (R p).1).card) ∧
    SixCuts (fun p => (p.1,(R p).1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · unfold PathSubtour.Nonconstant
    decide +kernel
  · unfold SixCuts
    decide +kernel

theorem disconnect :
    CapComplement R retained ∧ ¬Connected (fun p => (p.1,(R p).1)) retained := by
  refine ⟨?_,fun hc => ?_⟩
  · unfold CapComplement
    decide +kernel
  · let f (i : Fin 8) := decide (i ∈ ({0,2,3} : Finset (Fin 8)))
    have he : ∀ p ∈ retained, f p.1 = f (R p).1 := by unfold f; decide +kernel
    have := hc f he 0 1
    exact absurd this (by unfold f; decide +kernel)

theorem exact_rows :
    (∀ j, CapComplement R (rows j)) ∧
    (∀ j, Connected (fun p => (p.1,(R p).1)) (rows j)) ∧
    (∀ p, (∑ j, useArc (rows j) p) = 2) := by
  refine ⟨?_,?_,?_⟩
  · unfold CapComplement
    decide +kernel
  · unfold Connected
    decide +kernel
  · decide +kernel

theorem cover : SimpleSplit R (k := 1) (fun j => useArc (rows j)) :=
  complement_list (k := 1) strict.1 rows exact_rows.1 exact_rows.2.1
    (fun p => (exact_rows.2.2 p).le)

#print axioms strict
#print axioms disconnect
#print axioms cover

end
end RailBridge.Subdivision.LineCore.CapChoice
