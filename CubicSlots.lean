import HexagonEdges
import HexagonBits
import CycleMatching

/-!
# Perfect matchings on cubic slots

A 3-edge-connected cubic graph gives a fractional perfect matching at weight 1/3.
Thus, a finite list of perfect matchings gives an equal count for each edge.
-/

namespace Hexagon

open Finset RailBridge

theorem Wiring.regular {V E : Type} [Fintype V] [Fintype E]
    (w : Wiring V E) (F : V → ℕ) :
    (∑ e, (F (w.ends e).1 + F (w.ends e).2)) = 3 * ∑ u, F u := by
  exact CyclePorts.port_regular w.port F

theorem matching_law {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (F : J → Finset E),
      (∀ j v, ∃! i, w.edge v i ∈ F j) ∧
      ∀ e, 3 * (univ.filter fun j => e ∈ F j).card = Fintype.card J := by
  exact CyclePorts.odd_matching_law (by decide : Odd 3) w.port w.distinct
    (fun f hf => (Nat.sub_le 3 1).trans (hc f hf))

#print axioms Wiring.regular
#print axioms matching_law

end Hexagon
