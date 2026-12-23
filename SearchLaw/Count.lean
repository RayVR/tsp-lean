import SearchLaw.Rows
import EulerBasis

/-!
# Count the edges at each of the three frequencies

There are exactly two more edges at one third than twice the number of single edges.
The group at the first vertex accounts for the difference of two.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)} {c : SearchGroup V E} {D : Finset E}

theorem SearchGroups.covers_all (h : SearchGroups g r (univ.erase r) L) :
    L.biUnion SearchGroup.edges = univ := by
  rw [h.cover,insert_erase (mem_univ _)]
  ext e
  simp

omit [Fintype V] in
theorem SearchGroups.count_low {U : Finset V} (h : SearchGroups g r U L) (hd : LowEdges L D) :
    (D ∩ L.biUnion SearchGroup.edges).card = ∑ c ∈ L, if 3 ≤ c.edges.card then 2 else 0 := by
  rw [inter_biUnion]
  rw [card_biUnion (fun a ha b hb hn => (h.blocks ha hb hn).mono
    inter_subset_right inter_subset_right)]
  exact sum_congr rfl fun c hc => (hd c hc).2

omit [Fintype V] in
theorem SpanningGroups.count_singles {U : Finset V} (h : SpanningGroups g r U L) :
    (singles L).card = ∑ c ∈ L, if c.edges.card = 1 then 1 else 0 := by
  let z (a : SearchGroup V E) := if a.edges.card = 1 then a.edges else ∅
  have hs (a) : z a ⊆ a.edges := by unfold z; split <;> simp
  change (L.biUnion z).card = _
  rw [card_biUnion (fun a ha b hb hn => (h.blocks ha hb hn).mono (hs a) (hs b))]
  apply sum_congr rfl
  intro a _
  unfold z
  split <;> simp_all only [card_empty]

private theorem fourth_group (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) {b : SearchGroup V E} (hb : b ∈ L) (he : b.edges = star g r)
    (hc : c ∈ L) : c.edges.card = 4 ↔ c = b := by
  constructor
  · intro h₄
    have hs := h.incident c hc
    rw [h.center_eq_root hg hc h₄.ge,← he] at hs
    exact Classical.byContradiction fun hn =>
      disjoint_left.mp (h.blocks hc hb hn) hs.1 (hs.2 hs.1)
  rintro rfl
  rw [he,hg.degree]

/-- The number of edges with the low frequency exceeds twice the number of single edges by two. -/
theorem SearchGroups.count (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∃ b ∈ L, b.center = r ∧ b.edges = star g r)
    (hd : LowEdges L D) :
    D.card = 2 * (singles L).card + 2 ∧ 2 * (singles L).card + 2 ≤ Fintype.card V := by
  obtain ⟨b,hb,_,he⟩ := hr
  have hk (a) (ha : a ∈ L) : 1 ≤ a.edges.card ∧ a.edges.card ≤ 4 :=
    ⟨card_pos.mpr ⟨_,(h.incident a ha).1⟩,
     (card_le_card (h.incident a ha).2).trans_eq (hg.degree _)⟩
  have hc := h.count_low hd
  rw [h.covers_all,inter_univ] at hc
  have h₁ : 2 * (∑ a ∈ L, a.edges.card) + 2 * (singles L).card =
      (∑ _ ∈ L, 4) + D.card + (∑ a ∈ L, if a = b then 2 else 0) := by
    rw [h.count_singles,hc,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have := hk a ha
    simp only [← fourth_group h hg hb he ha]
    split_ifs <;> omega
  have h₂ : D.card + 2 * (singles L).card ≤ ∑ _ ∈ L, 2 := by
    rw [hc,h.count_singles,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    split_ifs <;> omega
  have h₃ := card_erase_add_one (mem_univ r)
  rw [card_univ] at h₃
  rw [← card_biUnion h.blocks,h.covers_all,card_univ,Turns.four_count hg hl,
    sum_ite_eq',if_pos hb,sum_const,smul_eq_mul,h.size] at h₁
  rw [sum_const,smul_eq_mul,h.size] at h₂
  omega

#print axioms SearchGroups.count

/-- The first star contains two low edges and no single edge. -/
theorem SearchGroups.first_star (h : SearchGroups g r (univ.erase r) L)
    (hg : Quartic g) (hr : ∃ b ∈ L, b.center = r ∧ b.edges = star g r)
    (hd : LowEdges L D) :
    Disjoint (singles L) (star g r) ∧ (D ∩ star g r).card = 2 := by
  obtain ⟨b,hb,_,he⟩ := hr
  have hk : b.edges.card = 4 := by rw [he,hg.degree]
  rw [← he,(hd b hb).2,hk,if_pos (by decide)]
  refine ⟨?_,rfl⟩
  rw [disjoint_left]
  intro e hs
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hs
  split at ha'
  · next h₁ =>
    have hn : a ≠ b := by rintro rfl; omega
    exact disjoint_left.mp (h.blocks ha hb hn) ha'
  exact (not_mem_empty e ha').elim

#print axioms SearchGroups.first_star

end
end RailBridge.Paired
