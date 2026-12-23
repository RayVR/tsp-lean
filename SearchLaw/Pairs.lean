import SearchLaw.Groups

/-!
# Two incident edges at each search vertex

In each group of at least three edges, select two edges outside the tree.
Give each selected edge a low frequency. At a vertex with a group of two or more edges,
two incident edges still have high frequency. The parent edge can supply one of them.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {U : Finset V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}

/-- Select two edges outside the tree from each group of three or four edges. -/
def LowEdges (L : Finset (SearchGroup V E)) (D : Finset E) : Prop :=
  ∀ c ∈ L, c.link ∉ D ∧ (D ∩ c.edges).card = if 3 ≤ c.edges.card then 2 else 0

omit [Fintype V] in
theorem SearchGroups.low (h : SearchGroups g r U L) : ∃ D, LowEdges L D := by
  have hc (b : SearchGroup V E) (hb : b ∈ L) :
      ∃ A ⊆ b.edges.erase b.link, A.card = if 3 ≤ b.edges.card then 2 else 0 := by
    apply exists_subset_card_eq
    rw [card_erase_of_mem (h.incident b hb).1]
    split <;> omega
  choose! A hA hsize using hc
  refine ⟨L.biUnion A,fun b hb => ?_⟩
  have he : L.biUnion A ∩ b.edges = A b := by
    refine Subset.antisymm ?_ (subset_inter (subset_biUnion_of_mem A hb)
      (subset_erase.mp (hA b hb)).1)
    intro e he
    obtain ⟨a,ha,hae⟩ := mem_biUnion.mp (mem_inter.mp he).1
    by_cases eq : a = b
    · exact eq ▸ hae
    exact absurd (mem_inter.mp he).2
      (disjoint_left.mp (h.blocks ha hb eq) ((subset_erase.mp (hA a ha)).1 hae))
  refine ⟨fun hi => (subset_erase.mp (hA b hb)).2 ?_,by rw [he,hsize b hb]⟩
  rw [← he]
  exact mem_inter.mpr ⟨hi,(h.incident b hb).1⟩

omit [Fintype V] in
theorem SpanningGroups.parent_outside (h : SpanningGroups g r U L)
    (hc : c ∈ L) (hne : c.center ∈ U) :
    ∃ b ∈ L, b.link ∈ star g c.center \ c.edges := by
  obtain ⟨b,hb,hn,hi⟩ := h.parent c.center hne
  have hd := h.blocks hb hc (fun eq => hn (congrArg SearchGroup.center eq))
  exact ⟨b,hb,mem_sdiff.mpr ⟨hi,disjoint_left.mp hd (h.incident _ hb).1⟩⟩

theorem SearchGroups.center_eq_root (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hc : c ∈ L) (hs : 4 ≤ c.edges.card) : c.center = r := by
  by_contra hn
  obtain ⟨_,_,hlink⟩ := h.parent_outside hc (mem_erase.mpr ⟨hn,mem_univ _⟩)
  have he := eq_of_subset_of_card_le (h.incident c hc).2 ((hg.degree _).le.trans hs)
  exact (mem_sdiff.mp hlink).2 (he.symm ▸ (mem_sdiff.mp hlink).1)

theorem SearchGroups.full_center (h : SearchGroups g r (univ.erase r) L)
    (hr : ∃ b ∈ L, b.center = r ∧ b.edges = star g r)
    (hc : c ∈ L) : c.center ∈ univ.erase r ∨ c.edges = star g c.center := by
  by_cases he : c.center ≠ r
  · exact Or.inl (mem_erase.mpr ⟨he,mem_univ _⟩)
  replace he := not_not.mp he
  right
  rw [he]
  obtain ⟨b,hb,_,hbe⟩ := hr
  by_cases hbc : c = b
  · rwa [hbc]
  obtain ⟨hi,hs⟩ := h.incident c hc
  rw [he,← hbe] at hs
  exact absurd (hs hi) (disjoint_left.mp (h.blocks hc hb hbc) hi)

omit [Fintype V] in
theorem SearchGroups.common_center (h : SearchGroups g r U L)
    (hg : Quartic g) (hr : c.center ∈ U ∨ c.edges = star g c.center)
    {b : SearchGroup V E} (hc : c ∈ L) (hb : b ∈ L)
    (he : c.center = b.center) (hs : 2 ≤ c.edges.card) (ht : 2 ≤ b.edges.card) :
    c = b := by
  by_contra hn
  have hsub := (h.incident b hb).2
  rw [← he] at hsub
  have hfull : c.edges ∪ b.edges = star g c.center := by
    apply eq_of_subset_of_card_le (union_subset (h.incident c hc).2 hsub)
    rw [card_union_of_disjoint (h.blocks hc hb hn),hg.degree]
    omega
  have hu : c.center ∈ U := hr.resolve_right (fun heq =>
    disjoint_left.mp (h.blocks hc hb hn) (heq.symm ▸ hsub (h.incident _ hb).1)
      (h.incident _ hb).1)
  obtain ⟨a,ha,hne,hp⟩ := h.parent c.center hu
  rw [← hfull,mem_union] at hp
  have hlink := (h.incident a ha).1
  rcases hp with hp|hp
  · exact disjoint_left.mp (h.blocks ha hc (fun e => hne (congrArg SearchGroup.center e))) hlink hp
  exact disjoint_left.mp (h.blocks ha hb (fun e =>
    hne ((congrArg SearchGroup.center e).trans he.symm))) hlink hp

omit [Fintype V] in
private theorem high_pair (h : SearchGroups g r U L)
    (hg : Quartic g) (hr : c.center ∈ U ∨ c.edges = star g c.center)
    (hd : LowEdges L D) (hc : c ∈ L) (hs : 2 ≤ c.edges.card) :
    ∃ M ⊆ star g c.center \ D, M.card = 2 ∧ (c.edges.card = 2 → M = c.edges) := by
  have he := (hd c hc).2
  rw [inter_comm] at he
  have ht := card_sdiff_add_card_inter c.edges D
  have hsub : c.edges \ D ⊆ star g c.center \ D :=
    sdiff_subset_sdiff (h.incident c hc).2 (Subset.refl _)
  by_cases hk : c.edges.card = 2
  · have h₁ : c.edges \ D = c.edges := by
      apply eq_of_subset_of_card_le sdiff_subset
      split at he <;> omega
    exact ⟨c.edges,h₁ ▸ hsub,hk,fun _ => rfl⟩
  suffices 2 ≤ (star g c.center \ D).card by
    obtain ⟨M,hm,hm'⟩ := exists_subset_card_eq this
    exact ⟨M,hm,hm',fun h => (hk h).elim⟩
  rw [if_pos (show 3 ≤ c.edges.card by omega)] at he
  by_cases heq : c.edges = star g c.center
  · have h₁ : c.edges.card = 4 := by rw [heq,hg.degree]
    exact le_trans (by omega) (card_le_card hsub)
  obtain ⟨b,hb,hb'⟩ := h.parent_outside hc (hr.resolve_right heq)
  have hlt : c.edges \ D ⊂ star g c.center \ D := by
    refine ⟨hsub,fun hinc => ?_⟩
    exact (mem_sdiff.mp hb').2 (mem_sdiff.mp (hinc
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hb').1,(hd b hb).1⟩))).1
  have := card_lt_card hlt
  omega

omit [Fintype V] in
/-- Each nonroot center with a group of two or more edges gets a high pair.
A group of size two is its own pair. The full root star also gets a high pair. -/
theorem SearchGroups.pairs (h : SearchGroups g r U L)
    (hg : Quartic g)
    (hd : LowEdges L D) :
    ∃ M : V → Finset E, (∀ v, M v ⊆ star g v ∧ (M v).card = 2) ∧
      ∀ c ∈ L, (c.center ∈ U ∨ c.edges = star g c.center) → 2 ≤ c.edges.card →
        M c.center ⊆ star g c.center \ D ∧ (c.edges.card = 2 → M c.center = c.edges) := by
  have ex (v) : ∃ P ⊆ star g v, P.card = 2 ∧
      ∀ c ∈ L, c.center = v → (c.center ∈ U ∨ c.edges = star g c.center) → 2 ≤ c.edges.card →
        P ⊆ star g v \ D ∧ (c.edges.card = 2 → P = c.edges) := by
    by_cases hv : ∃ c ∈ L, c.center = v ∧ (c.center ∈ U ∨ c.edges = star g c.center) ∧ 2 ≤ c.edges.card
    · obtain ⟨a,ha,rfl,hr,hs⟩ := hv
      obtain ⟨P,hp,hcard,heq⟩ := high_pair h hg hr hd ha hs
      refine ⟨P,hp.trans sdiff_subset,hcard,fun c hc he hu ht => ?_⟩
      rw [h.common_center hg hu hc ha he ht hs]
      exact ⟨hp,heq⟩
    obtain ⟨P,hp,hc⟩ := exists_subset_card_eq (show 2 ≤ (star g v).card by rw [hg.degree]; decide)
    exact ⟨P,hp,hc,fun c hc he hu ht => (hv ⟨c,hc,he,hu,ht⟩).elim⟩
  choose M hm hcard hpair using ex
  exact ⟨M,fun v => ⟨hm v,hcard v⟩,fun c hc hu hs => hpair c.center c hc rfl hu hs⟩

#print axioms SearchGroups.pairs

end
end RailBridge.Paired
