import LinkPairs.Cover
import LinkPairs.Minimum
import LinkPairs.Tours

/-!
# A network with three or more links at each selected adjacency

The graph on the blocks can have cycles. It needs only a connected
simple spanning subgraph of maximum degree twelve with three available
links at each edge. The full graph needs no given orientation or coloring.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {J : Type} [Fintype J] {z : V → Bool} {d : J → I × I} {u : J × Bool → E}

/-- The twelve walks have the exact count for each pair of incident
edges. The protected set can include six edges of each block and
all links except three at each selected adjacency. -/
theorem triple_links [Nonempty V] (hg : ∀ v, (star g v).card = 4)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) (hc : Connected d univ)
    (hn : ∀ j, (d j).1 ≠ (d j).2) (hd : Function.Injective (fun j => s((d j).1,(d j).2)))
    (hw : ∀ i, (star d i).card ≤ 12)
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    (ht : ∀ j, 3 ≤ (parallelLinks g l (d j) \ Z).card) :
    Quartic g ∧ TwelveTurns g Z := by
  have h := triple_quartic hg hl hs hc (fun j => (ht j).trans (card_le_card sdiff_subset))
  obtain ⟨u,hu,he⟩ := select_two z hn hd ht
  exact ⟨h,hu.walks h hz hl hs hc hw hi he⟩

#print axioms triple_links

end
end RailBridge.SixBlock
