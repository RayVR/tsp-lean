import SearchLaw.Pairs
import SearchLaw.Fixed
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
theorem hit_large (hg : Quartic g) {X A P : Finset E} {v : V}
    (hev : Even (X ∩ star g v).card) (ha : A ⊆ star g v) (hsize : 3 ≤ A.card)
    (hp : P ⊆ star g v) (hh : (X ∩ P).Nonempty) : (X ∩ A).Nonempty := by
  have hx : 0 < (X ∩ star g v).card := card_pos.mpr
    (hh.mono (inter_subset_inter (Subset.refl _) hp))
  apply Classical.byContradiction
  intro hnone
  have hsub : X ∩ star g v ⊆ star g v \ A := fun e h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hi =>
      hnone ⟨e,mem_inter.mpr ⟨(mem_inter.mp h).1,hi⟩⟩⟩
  have hs := card_le_card hsub
  rw [card_sdiff ha,hg.degree] at hs
  obtain ⟨k,hk⟩ := hev
  omega

omit [Fintype V] in
theorem SearchGroups.after_repair {U : Finset V} (h : SearchGroups g r U L)
    {X : Finset E} (hh : ∀ c ∈ L, 2 ≤ c.edges.card → (X ∩ c.edges).Nonempty)
    (f : V → Bool) (hf : ∀ e ∈ X ∪ (singles L \ X), f (g e).1 = f (g e).2) :
    ∀ x ∈ U, f r = f x := by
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
  exact h.connect f hc

/-- It suffices to add the missing edges of one-edge groups. -/
theorem SearchGroups.connected (h : SearchGroups g r (univ.erase r) L)
    {X : Finset E} (hh : ∀ c ∈ L, 2 ≤ c.edges.card → (X ∩ c.edges).Nonempty) :
    Connected g (X ∪ (singles L \ X)) := by
  intro f hf u v
  have ht (x) : f r = f x := by
    by_cases hx : x = r
    · rw [hx]
    exact h.after_repair hh f hf x (mem_erase.mpr ⟨hx,mem_univ _⟩)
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
  obtain ⟨M,hm,hp⟩ := h.pairs hg hd
  obtain ⟨q,hq,X,he,hb,hs⟩ := pair_counts hg hl h6 hn hm ∅ (by simp)
    (fun e => if e ∈ D then 1 else 2) (fun _ => 2) (fun e => by by_cases he : e ∈ D <;> simp [he])
    (fun _ => Or.inr rfl)
  have hev (i) : EvenState g (X i) := fun f => by simpa using he i f
  refine ⟨q,hq,X,hev,?_,hb⟩
  intro i c hc hc'
  obtain ⟨hhi,heq⟩ := hp c hc (h.full_center hr hc) hc'
  have hh := pair_hit (D := X) (hm c.center).2
    (fun e h => by rw [hb e,if_neg (mem_sdiff.mp (hhi h)).2]) (hs c.center) i
  by_cases h₂ : c.edges.card = 2
  · rwa [heq h₂] at hh
  exact hit_large hg (CycleMidpoint.degree_even (hev i) _) (h.incident c hc).2 (by omega) (hm _).1 hh

#print axioms SearchGroups.rows

variable {t : E}

/-- At a center away from the two ends of t, the high pair of the search avoids the first star. -/
private theorem pair_interior (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hr : (⟨r,t,star g r⟩ : SearchGroup V E) ∈ L)
    (hc : c ∈ L) (hne : t ∉ star g c.center) (hs : 2 ≤ c.edges.card)
    {P : Finset E} (hp : P ⊆ star g c.center) (he : c.edges.card = 2 → P = c.edges) :
    Disjoint P (star g r) := by
  let a : SearchGroup V E := ⟨r,t,star g r⟩
  have ht : t ∈ star g r := (h.incident _ hr).1
  have hn : c.center ≠ r := fun h => hne (h.symm ▸ ht)
  have hd : Disjoint c.edges (star g r) :=
    h.blocks hc hr (fun eq => hn (congrArg SearchGroup.center eq))
  by_cases hs' : c.edges.card = 2
  · rwa [he hs']
  obtain ⟨b,hb,hb'⟩ := h.parent_outside hc (mem_erase.mpr ⟨hn,mem_univ _⟩)
  have hb₁ : b ≠ a := by
    intro eq
    rw [eq] at hb'
    exact hne (mem_sdiff.mp hb').1
  have hs₁ : star g c.center \ c.edges = {b.link} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hb')
    rw [card_sdiff (h.incident c hc).2,hg.degree,card_singleton]
    omega
  rw [disjoint_left]
  intro e hep hei
  have eq := mem_singleton.mp (hs₁ ▸ (mem_sdiff.mpr
    ⟨hp hep,fun he => disjoint_left.mp hd he hei⟩ : e ∈ star g c.center \ c.edges))
  subst e
  exact disjoint_left.mp (h.blocks hb hr hb₁) (h.incident _ hb).1 hei

/-- Keep the first tree edge in all rows. Give each other edge at the first vertex
frequency one third. The counts on interior edges stay the same. -/
theorem SearchGroups.fixed_rows (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : (⟨r,t,star g r⟩ : SearchGroup V E) ∈ L)
    (hx : ∃ b ∈ L, b.center ≠ r ∧ t ∈ star g b.center ∧ b.edges.card = 3)
    (hd : LowEdges L D) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i, t ∈ X i) ∧
      (∀ i, Connected g (X i ∪ (singles L \ X i))) ∧
      ∀ e, e ≠ t → (∑ i, if e ∈ X i then 1 else 0) =
        q * (if e ∈ D ∪ star g r then 1 else 2) := by
  have hroot : ∃ b ∈ L, b.center = r ∧ b.edges = star g r := ⟨_,hr,rfl,rfl⟩
  obtain ⟨M,hm,hp⟩ := h.pairs hg hd
  obtain ⟨q,hq,X,he,ht,hb,hs⟩ := fixed_edge_counts hg hl h6 hn hm t
    (fun e => if e ∈ D ∪ star g r then 1 else 2) (fun _ => 2)
    (fun e => by by_cases h : e ∈ D ∪ star g r <;> simp [h]) (fun _ => Or.inr rfl)
  refine ⟨q,hq,X,he,ht,?_,hb⟩
  intro i
  apply h.connected
  intro c hc hc'
  have htr : t ∈ star g r := (h.incident _ hr).1
  by_cases htc : t ∈ star g c.center
  · by_cases eq : c.center = r
    · have h₄ : c = ⟨r,t,star g r⟩ :=
        h.common_center hg (h.full_center hroot hc) hc hr eq hc' (by change 2 ≤ (star g r).card; rw [hg.degree]; decide)
      rw [h₄]
      exact ⟨t,mem_inter.mpr ⟨ht i,htr⟩⟩
    obtain ⟨b,hb,hne,hbt,hb₃⟩ := hx
    have hsame : c.center = b.center := by
      have ht₁ := (CycleMidpoint.star_iff hl).mp htc
      have ht₂ := (CycleMidpoint.star_iff hl).mp hbt
      have ht₃ := (CycleMidpoint.star_iff hl).mp htr
      rcases ht₃ with h₃|h₃
      · exact (ht₁.resolve_left fun h => eq (h.symm.trans h₃)).symm.trans
          (ht₂.resolve_left fun h => hne (h.symm.trans h₃))
      exact (ht₁.resolve_right fun h => eq (h.symm.trans h₃)).symm.trans
        (ht₂.resolve_right fun h => hne (h.symm.trans h₃))
    have h₃ : c.edges.card = 3 := by rw [h.common_center hg (h.full_center hroot hc) hc hb hsame hc' (by omega),hb₃]
    exact hit_large hg (CycleMidpoint.degree_even (he i) _) (h.incident _ hc).2 h₃.ge (Subset.refl _)
      ⟨t,mem_inter.mpr ⟨ht i,htc⟩⟩
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt (CycleMidpoint.star_iff hl).mpr htc)
  obtain ⟨hhi,heq⟩ := hp c hc (h.full_center hroot hc) hc'
  have hdis := pair_interior h hg hr hc htc hc' (hm c.center).1 heq
  have hh := pair_hit (D := X) (hm c.center).2 (fun e h => by
    have hei := disjoint_left.mp hdis h
    have het : e ≠ t := fun eq => hei (eq.symm ▸ htr)
    have hn : e ∉ D ∪ star g r := fun he =>
      (mem_union.mp he).elim (mem_sdiff.mp (hhi h)).2 hei
    rw [hb e het,if_neg hn]) (hs c.center (Ne.symm h₁) (Ne.symm h₂)) i
  by_cases hk : c.edges.card = 2
  · rwa [heq hk] at hh
  exact hit_large hg (CycleMidpoint.degree_even (he i) _) (h.incident _ hc).2 (by omega) (hm _).1 hh

#print axioms SearchGroups.fixed_rows

end
end RailBridge.Paired
