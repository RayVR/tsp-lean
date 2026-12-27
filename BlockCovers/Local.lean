import BlockCovers.Tours

/-!
# An edge test for the tour bound

A witness for each edge suffices. Minimality forces consistency across
all witnesses. The other side of a witness also contains an edge.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture FractionalCuts TSPRealTours
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S T : Finset V}

abbrev certified (g : E → V × V) := {S : Finset V // Minimal g S ∧ Available g S}

private theorem two_blocks [Nonempty V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ e, ∃ A, Minimal g A ∧ Available g A ∧ ((g e).1 ∈ A ∨ (g e).2 ∈ A)) :
    Nontrivial (certified g) := by
  let v := Classical.arbitrary V
  obtain ⟨e,_⟩ := card_pos.mp (show 0 < (star g v).card by rw [hg.degree]; decide)
  obtain ⟨A,hm,ha,_⟩ := hc e
  have h : 0 < (inside g Aᶜ).card := by
    have hh := paid_counts hg hl Aᶜ
    rw [border_compl,card_compl,hm.2.2.1] at hh
    have := hm.1
    have := hm.2.1
    omega
  obtain ⟨f,hf⟩ := card_pos.mp h
  obtain ⟨B,hn,hb,hf'⟩ := hc f
  refine ⟨⟨⟨A,hm,ha⟩,⟨B,hn,hb⟩,?_⟩⟩
  intro h'
  have hab : A = B := congrArg Subtype.val h'
  subst B
  simp only [mem_inside,mem_compl] at hf
  exact hf'.elim hf.1 hf.2

/-- Check each edge independently. No partition, port orders across
blocks or edge colors are part of the input. -/
theorem local_tours [Nonempty V]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hc : ∀ e, ∃ A, Minimal g A ∧ Available g A ∧ ((g e).1 ∈ A ∨ (g e).2 ∈ A)) :
    SubtourFeasible (graphPoint 4 g) ∧ Fixed g (fun i : certified g => i.val) := by
  letI := two_blocks hg hl hc
  apply covered_tours hg hl h6
  · exact fun i j _ h h' => Subtype.ext (i.property.1.unique j.property.1 h6 h h')
  · intro e
    obtain ⟨A,hm,hv,h⟩ := hc e
    exact ⟨⟨A,hm,hv⟩,h⟩
  exact fun i => i.property.2

#print axioms local_tours

end
end RailBridge.SixBlock.Cover
