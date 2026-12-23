import SearchLaw.Tours

/-!
# Disjoint pairs at each search vertex

Select two edges for each group of size at least two. A group that lacks only its parent edge
can use that edge as one member of the pair. All search links remain available.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}

/-- Edges of D have frequency one third. The other edges have frequency two thirds.
Keep each search link at the higher frequency. -/
def SearchQuota (g : E → V × V) (r : V) (L : Finset (SearchGroup V E)) (D : Finset E) : Prop :=
  ∀ c ∈ L, c.link ∉ D ∧ (D ∩ c.edges).card =
      if c.center ≠ r ∧ 3 ≤ c.edges.card ∧ c.edges.card + 1 = (star g c.center).card
        then c.edges.card - 1 else c.edges.card - 2

omit [Fintype V] in
theorem SpanningGroups.low_many {U : Finset V} (h : SpanningGroups g r U L) :
    ∃ D : Finset E, SearchQuota g r L D := by
  have choose_edges (c) (hc : c ∈ L) :
      ∃ A ⊆ c.edges.erase c.link, A.card =
      if c.center ≠ r ∧ 3 ≤ c.edges.card ∧ c.edges.card + 1 = (star g c.center).card
        then c.edges.card - 1 else c.edges.card - 2 := by
    apply exists_subset_card_eq
    rw [card_erase_of_mem (h.incident c hc).1]
    split <;> omega
  choose! A hA hsize using choose_edges
  refine ⟨L.biUnion A,fun c hc => ?_⟩
  have he : L.biUnion A ∩ c.edges = A c := by
    refine Subset.antisymm ?_ (subset_inter (subset_biUnion_of_mem A hc)
      (subset_erase.mp (hA c hc)).1)
    intro e hi
    obtain ⟨a,ha,hae⟩ := mem_biUnion.mp (mem_inter.mp hi).1
    by_cases eq : a = c
    · exact eq ▸ hae
    exact absurd (mem_inter.mp hi).2
      (disjoint_left.mp (h.blocks ha hc eq) ((subset_erase.mp (hA a ha)).1 hae))
  refine ⟨fun hi => (subset_erase.mp (hA c hc)).2 ?_,by rw [he,hsize c hc]⟩
  rw [← he]
  exact mem_inter.mpr ⟨hi,(h.incident c hc).1⟩

omit [Fintype V] in
theorem high_single (hd : SearchQuota g r L D) : Disjoint (singles L) D := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp he
  split at ha'
  · next hk =>
    have hp := card_pos.mpr (show (D ∩ a.edges).Nonempty from ⟨e,mem_inter.mpr ⟨he',ha'⟩⟩)
    have ht := (hd a ha).2
    split at ht <;> omega
  exact not_mem_empty e ha'

private theorem mark_exists (h : SpanningGroups g r (univ.erase r) L)
    (hd : SearchQuota g r L D)
    (hc : c ∈ L) (hs : 2 ≤ c.edges.card) :
    ∃ M ⊆ star g c.center \ D, M.card = 2 ∧
      (M ⊆ c.edges ∨ c.edges.card + 1 = (star g c.center).card) := by
  have hsub : c.edges \ D ⊆ star g c.center \ D :=
    sdiff_subset_sdiff (h.incident c hc).2 (Subset.refl _)
  by_cases ht : 2 ≤ (c.edges \ D).card
  · obtain ⟨M,hm,hM⟩ := exists_subset_card_eq ht
    exact ⟨M,hm.trans hsub,hM,Or.inl (hm.trans sdiff_subset)⟩
  have hn := (hd c hc).2
  rw [inter_comm] at hn
  have hsum := card_sdiff_add_card_inter c.edges D
  split at hn
  · next hh =>
    obtain ⟨a,ha,he⟩ := h.parent_outside hc (mem_erase.mpr ⟨hh.1,mem_univ _⟩)
    have hi : c.edges \ D ⊂ star g c.center \ D := by
      refine ⟨hsub,fun h' => ?_⟩
      exact (mem_sdiff.mp he).2 (mem_sdiff.mp (h'
        (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,(hd a ha).1⟩))).1
    have := card_lt_card hi
    obtain ⟨M,hm,hM⟩ := exists_subset_card_eq
      (show 2 ≤ (star g c.center \ D).card by omega)
    exact ⟨M,hm,hM,Or.inr hh.2.2⟩
  omega

omit [Fintype V] in
private theorem mark_subset {U : Finset V} {b : SearchGroup V E}
    {P : Finset E} (h : SpanningGroups g r U L) (hc : c ∈ L) (hb : b ∈ L)
    (hne : c ≠ b) (hv : c.center = b.center) (hs : 2 ≤ b.edges.card)
    (hp : P ⊆ c.edges ∨ c.edges.card + 1 = (star g c.center).card) : P ⊆ c.edges := by
  refine hp.resolve_right fun eq => ?_
  have ht := (h.incident b hb).2
  rw [← hv] at ht
  have ht' := card_le_card (union_subset (h.incident c hc).2 ht)
  rw [card_union_of_disjoint (h.blocks hc hb hne),← eq] at ht'
  omega

/-- At one vertex, different groups of size at least two get disjoint pairs.
A pair that leaves its group still forces a hit by parity. -/
theorem SpanningGroups.marks (h : SpanningGroups g r (univ.erase r) L)
    (hd : SearchQuota g r L D) :
    ∃ M : ↥(L.filter fun c => 2 ≤ c.edges.card) → Finset E,
      (∀ j, M j ⊆ star g j.val.center \ D ∧ (M j).card = 2) ∧
      (∀ i j, i ≠ j → i.val.center = j.val.center → Disjoint (M i) (M j)) ∧
      ∀ j, M j ⊆ j.val.edges ∨ j.val.edges.card + 1 = (star g j.val.center).card := by
  let J := L.filter fun c => 2 ≤ c.edges.card
  choose M hm hp ht using fun j : ↥J =>
    mark_exists h hd (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
  refine ⟨M,fun i => ⟨hm i,hp i⟩,?_,ht⟩
  intro i j hn hv
  obtain ⟨hi,hsi⟩ := mem_filter.mp i.property
  obtain ⟨hj,hsj⟩ := mem_filter.mp j.property
  have hne : i.val ≠ j.val := fun he => hn (Subtype.ext he)
  exact (h.blocks hi hj hne).mono (mark_subset h hi hj hne hv hsj (ht i))
    (mark_subset h hj hi (Ne.symm hne) hv.symm hsi (ht j))

#print axioms SpanningGroups.marks

omit [Fintype V] in
theorem mark_hit {X P : Finset E}
    (hev : Even (X ∩ star g c.center).card) (ha : c.edges ⊆ star g c.center)
    (hp : P ⊆ star g c.center) (hh : (X ∩ P).Nonempty)
    (ht : P ⊆ c.edges ∨ c.edges.card + 1 = (star g c.center).card) :
    (X ∩ c.edges).Nonempty := by
  rcases ht with ht|ht
  · exact hh.mono (inter_subset_inter (Subset.refl _) ht)
  have hx : 0 < (X ∩ star g c.center).card := card_pos.mpr
    (hh.mono (inter_subset_inter (Subset.refl _) hp))
  by_contra hnone
  have hsub : X ∩ star g c.center ⊆ star g c.center \ c.edges := fun e h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hi =>
      hnone ⟨e,mem_inter.mpr ⟨(mem_inter.mp h).1,hi⟩⟩⟩
  have hs := card_le_card hsub
  rw [card_sdiff ha,← ht] at hs
  obtain ⟨k,hk⟩ := hev
  omega

#print axioms mark_hit

end
end RailBridge.Paired
