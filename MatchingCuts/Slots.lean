import MatchingCuts.Parts
import MatchingCuts.Reservations
import MatchingCuts.Splice

/-!
# Available slots and the equality cases

A child that loses a slot has two or more units of slack as soon
as one edge touches it. At equality a child that needs extra slots
has four or six selected ports. The smaller set cannot equal the
set of ports that go directly to the parent boundary.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

variable {q : Finset V → ℕ → Finset E} {Z : Finset E}

def permits (g : E → V × V) (q : Finset V → ℕ → Finset E) (X : Finset V) (i : ℕ) (e : E) :=
  e ∈ contacts g X ∧ (X.card = 1 ∨ 4 ≤ i ∨ e ∈ q X i)

omit [Fintype V] in
theorem available_le (hx : 5 ≤ X.card) (hd : Disjoint Z F) :
    used (permits g q) F X + blocked (q X) Z ≤ 2 * X.card := by
  let R := (range 4).filter fun i => q X i ⊆ Z
  have hs : Disjoint (slots (permits g q) F X) R := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨_,e,he,_,h|h|h⟩ := in_slots.mp hi
    · omega
    · have := mem_range.mp (mem_filter.mp hi').1
      omega
    exact disjoint_left.mp hd ((mem_filter.mp hi').2 h) he
  have hu : slots (permits g q) F X ∪ R ⊆ range (2 * X.card) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with hi|hi
    · exact (in_slots.mp hi).1
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  have := card_le_card hu
  rw [card_range,card_union_of_disjoint hs] at this
  exact this

omit [Fintype V] in
private theorem available_ge (hq : ∀ j, q X j ⊆ border g X)
    (ht : (F ∩ contacts g X).Nonempty) :
    2 * X.card ≤ used (permits g q) F X + blocked (q X) (border g X \ F) := by
  let R := (range 4).filter fun i => q X i ⊆ border g X \ F
  suffices h : range (2 * X.card) ⊆ slots (permits g q) F X ∪ R by
    have := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at this
    exact this
  intro i hi
  by_cases h : 4 ≤ i
  · obtain ⟨e,he⟩ := ht
    obtain ⟨he,h'⟩ := mem_inter.mp he
    exact mem_union_left _ (in_slots.mpr ⟨mem_range.mp hi,e,he,h',.inr (.inl h)⟩)
  by_cases he : q X i ⊆ border g X \ F
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
  obtain ⟨e,he,hf⟩ := not_subset.mp he
  have hb := hq i he
  exact mem_union_left _ (in_slots.mpr ⟨mem_range.mp hi,e,
    Classical.byContradiction fun hn => hf (mem_sdiff.mpr ⟨hb,hn⟩),touching hb,.inr (.inr he)⟩)

omit [Fintype V] in
theorem all_or_room (ht : (F ∩ contacts g X).Nonempty)
    (hu : used (permits g q) F X ≠ 2 * X.card) : X.card ≠ 1 := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨he,hc⟩ := mem_inter.mp he
  intro h
  apply hu
  have hs : range (2 * X.card) ⊆ slots (permits g q) F X :=
    fun i hi => in_slots.mpr ⟨mem_range.mp hi,e,he,hc,.inl h⟩
  exact le_antisymm (used_le _ _ _) ((card_range _).symm.le.trans (card_le_card hs))

def Ends (g : E → V × V) (F : Finset E) (C X : Finset V) :=
  ((F ∩ border g X).card = 6 ∧ border g X \ F ≠ traceOn g C X) ∨
  ((F ∩ border g X).card = 4 ∧ F ∩ border g X ≠ traceOn g C X)

theorem short_slots (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Major g X) (hq : Room (border g X) (traceOn g C X) (q X))
    (ht : (F ∩ contacts g X).Nonempty)
    (hu : used (permits g q) F X ≠ 2 * X.card) :
    load g F X + 2 ≤ 2 * used (permits g q) F X ∧
      (used (permits g q) F X < (F ∩ contacts g X).card →
        load g F X + 2 = 2 * used (permits g q) F X → Ends g F C X) := by
  have hf := available_ge hq.1 ht
  have hp := used_le (permits g q) F X
  have hm := card_sdiff_add_card_inter (border g X) F
  rw [inter_comm] at hm
  have hc := hx.2.2
  have hi := paid_counts hg hl X
  have hs : (F ∩ inside g X).card ≤ (inside g X).card := card_le_card inter_subset_right
  have he : load g F X = (F ∩ border g X).card + 2 * (F ∩ inside g X).card :=
    CycleMidpoint.shore_degrees hl F X
  obtain ⟨h₁,h₂⟩ := hq.2 (border g X \ F) sdiff_subset (by omega)
  refine ⟨by omega,fun hh h => ?_⟩
  have hn : (F ∩ contacts g X).card ≤ (F ∩ inside g X).card + (F ∩ border g X).card := by
    rw [contacts_eq hl,inter_union_distrib_left]
    exact card_union_le _ _
  rcases h₂ (by omega) with h'|⟨h',hd⟩|⟨h',hd⟩
  · omega
  · exact .inl ⟨by omega,hd⟩
  refine .inr ⟨by omega,?_⟩
  have h' : border g X \ (border g X \ F) = F ∩ border g X := by
    ext e
    simp only [mem_sdiff,mem_inter]
    tauto
  exact h' ▸ hd

#print axioms short_slots

end
end RailBridge.Paired.Ten
