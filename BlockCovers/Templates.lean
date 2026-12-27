import BlockCovers.Local
import BlockCovers.Copies
import BlockCovers.Small
import OddRings.Network

/-!
# A subgraph test with three templates

The templates have six, eight and nine cities. Different edges can
use different templates. At order at least eighteen each template
automatically has at most half the cities.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture FractionalCuts TSPRealTours
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S T : Finset V}

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem Copy.order {W F : Type} [Fintype W] {d : F → W × W}
    (h : Copy g S d) : Fintype.card W = S.card := by
  obtain ⟨ι,_⟩ := h
  exact (Fintype.card_congr ι).trans (Fintype.card_coe S)

theorem small_block
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hn : 2 * S.card ≤ Fintype.card V)
    (h : Copy g S corners ∨ Copy g S eight_edges ∨ Copy g S OddRing.pole) :
    Minimal g S ∧ Available g S := by
  rcases h with h|h|h
  · rw [← h.order] at hn
    exact h.certify hg hl h6 (by decide) hn (by decide) sparse_six
      (by decide +kernel) eight_choices (by decide)
  · rw [← h.order] at hn
    exact h.certify hg hl h6 (by decide) hn (by decide) sparse_eight
      (by decide +kernel) twelve_choices (by decide)
  rw [← h.order] at hn
  exact h.certify hg hl h6 (by decide) hn (by decide) sparse_nine
    OddRing.pole_degree OddRing.nine_choices (by decide)

/-- Each edge touches some copy of one of the three graphs.
The hypotheses impose no compatibility test on different copies.
Their sets of cities must coincide or be disjoint. -/
theorem small_tours [Nonempty V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hc : ∀ e, ∃ A : Finset V, 2 * A.card ≤ Fintype.card V ∧
      (Copy g A corners ∨ Copy g A eight_edges ∨ Copy g A OddRing.pole) ∧
      ((g e).1 ∈ A ∨ (g e).2 ∈ A)) :
    SubtourFeasible (graphPoint 4 g) ∧ Fixed g (fun i : certified g => i.val) := by
  apply local_tours hg hl h6
  intro e
  obtain ⟨A,hn,h,he⟩ := hc e
  obtain ⟨hm,hv⟩ := small_block hg hl h6 hn h
  exact ⟨A,hm,hv,he⟩

#print axioms small_block
#print axioms small_tours

end
end RailBridge.SixBlock.Cover
