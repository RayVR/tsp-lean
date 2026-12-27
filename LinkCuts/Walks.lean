import LinkCuts.OtherRows
import LinkCuts.Sizes
import LinkPairs.Tours

/-!
# Twelve walks with all turn quotas on a simple quotient

Internal cut sizes start at three. Cuts of the quotient need
eight, twelve or sixteen available links. Block degrees have no
upper bound.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {z : V → Bool} {T : I → Finset E}

theorem LinkCuts.walks [Nonempty V] [Nontrivial I] (h : LinkCuts (Prod.map l l ∘ g) Z)
    (hd : ∀ v, (star g v).card = 4) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hl : Function.Surjective l) (hs : ∀ i, Separated g (block l i))
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6) :
    Quartic g ∧ TwelveTurns g Z := by
  have hg := h.quartic hd hl hs
  have hc := quotient_connected hl (connected_of_four_cuts hg.cuts)
  obtain ⟨k,hk,hw⟩ := spread_coloring hg hz (fun i => (hs i).join)
    (fun i => Nat.le_trans (by decide : 3 ≤ 8) (h.degree i))
  exact ⟨hg,twelve_turns hg hk
    (proper_lift hg hl hs hk hi (fun P _ => hw.ranks h hc P))⟩

/-- No two links have the same pair of blocks. Protected edges
do not count towards the required number of exits. -/
theorem simple_links [Nonempty V] [Nontrivial I] (hd : ∀ v, (star g v).card = 4)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i))
    (hn : Set.InjOn (fun e => s(l (g e).1,l (g e).2)) (changes g l : Set E))
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    (hc : ∀ A : Finset I, A.Nonempty → A.card ≤ Aᶜ.card →
      min 16 (4 * A.card + 4) ≤ (border (Prod.map l l ∘ g) A \ Z).card) :
    Quartic g ∧ TwelveTurns g Z := by
  refine (simple_link_cuts ?_ hc).walks hd hz hl hs hi
  intro a ha b hb
  exact hn (mem_filter.mpr ⟨mem_univ _,ha⟩) (mem_filter.mpr ⟨mem_univ _,hb⟩)

#print axioms LinkCuts.walks
#print axioms simple_links

end
end RailBridge.SixBlock
