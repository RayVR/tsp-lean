import SearchLaw.Pairs
import PairFrequencies
import CycleMidpoint.Blocks

/-!
# A list of connected even multigraphs

Each edge set meets each group of at least two edges.
Double each missing edge that has a group to itself.
The resulting multigraph connects all vertices and has even degrees.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}

/-- The edges that have no other member in their search group. -/
def singles (L : Finset (SearchGroup V E)) : Finset E :=
  L.biUnion fun b => if b.edges.card = 1 then b.edges else ∅

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem LowEdges.disjoint (hd : LowEdges L D) : Disjoint (singles L) D := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp he
  split at ha'
  · next hk =>
    have he := (hd a ha).2
    rw [hk,if_neg (by decide)] at he
    exact (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp he)) ⟨e,mem_inter.mpr ⟨he',ha'⟩⟩
  exact not_mem_empty e ha'

omit [Fintype V] in
private theorem hit_large (hg : Quartic g) {X A P : Finset E} {v : V}
    (he : EvenState g X) (ha : A ⊆ star g v) (hsize : 3 ≤ A.card)
    (hp : P ⊆ star g v) (hh : (X ∩ P).Nonempty) : (X ∩ A).Nonempty := by
  have hx : 0 < (X ∩ star g v).card := card_pos.mpr
    (hh.mono (inter_subset_inter (Subset.refl _) hp))
  have hev := CycleMidpoint.degree_even he v
  apply Classical.byContradiction
  intro hnone
  have hsub : X ∩ star g v ⊆ star g v \ A := fun e h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hi =>
      hnone ⟨e,mem_inter.mpr ⟨(mem_inter.mp h).1,hi⟩⟩⟩
  have hs := card_le_card hsub
  rw [card_sdiff ha,hg.degree] at hs
  obtain ⟨k,hk⟩ := hev
  omega

/-- It suffices to add the missing edges of one-edge groups. -/
theorem SearchGroups.connected (h : SearchGroups g r (univ.erase r) L)
    {X : Finset E} (hh : ∀ c ∈ L, 2 ≤ c.edges.card → (X ∩ c.edges).Nonempty) :
    Connected g (X ∪ (singles L \ X)) := by
  intro f hf u v
  have hc (b) (hb : b ∈ L) : ∃ e ∈ b.edges, f (g e).1 = f (g e).2 := by
    by_cases hs : 2 ≤ b.edges.card
    · obtain ⟨e,he⟩ := hh b hb hs
      exact ⟨e,(mem_inter.mp he).2,hf _ (mem_union_left _ (mem_inter.mp he).1)⟩
    have hlink := (h.incident b hb).1
    have hp := card_pos.mpr ⟨_,hlink⟩
    have h₁ : b.edges.card = 1 := by omega
    refine ⟨_,hlink,hf _ ?_⟩
    by_cases hi : b.link ∈ X
    · exact mem_union_left _ hi
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,hb,by rwa [if_pos h₁]⟩,hi⟩)
  have ht (x) : f r = f x := by
    by_cases hx : x = r
    · rw [hx]
    exact h.connect f hc x (mem_erase.mpr ⟨hx,mem_univ _⟩)
  exact (ht u).symm.trans (ht v)

/-- All the edges have prescribed counts. Every group of size at least two meets every row. -/
theorem SearchGroups.rows (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : ∃ b ∈ L, b.center = r ∧ b.edges = star g r)
    (hd : LowEdges L D) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ i c, c ∈ L → 2 ≤ c.edges.card → (X i ∩ c.edges).Nonempty) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ D then 1 else 2) := by
  obtain ⟨M,hm,hp⟩ := h.pairs hg hr hd
  obtain ⟨q,hq,X,he,hb,hs⟩ := pair_counts hg hl h6 hn hm ∅ (by simp)
    (fun e => if e ∈ D then 1 else 2) (fun _ => 2) (fun e => by by_cases he : e ∈ D <;> simp [he])
    (fun _ => Or.inr rfl)
  have hev (i) : EvenState g (X i) := fun f => by simpa using he i f
  refine ⟨q,hq,X,hev,?_,hb⟩
  intro i c hc hc'
  obtain ⟨hhi,heq⟩ := hp c hc hc'
  have hh := pair_hit (D := X) (hm c.center).2
    (fun e h => by rw [hb e,if_neg (mem_sdiff.mp (hhi h)).2]) (hs c.center) i
  by_cases h₂ : c.edges.card = 2
  · rwa [heq h₂] at hh
  exact hit_large hg (hev i) (h.incident c hc).2 (by omega) (hm _).1 hh

#print axioms SearchGroups.rows

end
end RailBridge.Paired
