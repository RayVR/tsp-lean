import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Disjoint odd sets with no edges between them
-/

namespace RailBridge.SixBlock
open Finset
noncomputable section

variable {V : Type} {r : V → V → Prop}
    {s t a : Finset V} {F G : Finset (Finset V)}

/-- A family of odd sets in a vertex set. No vertex or edge joins two different members. -/
structure Islands (r : V → V → Prop) (s : Finset V) (F : Finset (Finset V)) : Prop where
  sub : ∀ a ∈ F, a ⊆ s
  odd : ∀ a ∈ F, a.card % 2 = 1
  apart : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, x ≠ y ∧ ¬r x y

/-- Each odd set needs one more vertex for a perfect matching. -/
def islandCost (F : Finset (Finset V)) : ℕ := ∑ a ∈ F, (a.card + 1)

/-- The condition on odd sets includes families which do not cover the complement of a cut. -/
def Room (r : V → V → Prop) (s : Finset V) : Prop :=
  ∀ F, Islands r s F → islandCost F ≤ s.card

theorem Islands.even (h : Islands r s F) : islandCost F % 2 = 0 := by
  have he : islandCost F = 2 * ∑ a ∈ F, (a.card + 1) / 2 := by
    rw [islandCost,mul_sum]
    exact sum_congr rfl fun a ha => by have := h.odd a ha; omega
  omega

theorem Islands.nonempty (h : Islands r s F) (ha : a ∈ F) : a.Nonempty :=
  card_pos.mp (by have := h.odd a ha; omega)

theorem Islands.subset (h : Islands r s F) (hf : G ⊆ F) : Islands r s G :=
  ⟨fun a ha => h.sub a (hf ha),fun a ha => h.odd a (hf ha),
    fun a ha b hb => h.apart a (hf ha) b (hf hb)⟩

theorem Islands.cover [DecidableEq V] (h : Islands r s F) : F.biUnion id ⊆ s :=
  biUnion_subset.mpr h.sub

theorem Islands.cost [DecidableEq V] (h : Islands r s F) : islandCost F = (F.biUnion id).card + F.card := by
  have hd : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro a ha b hb hne
    exact disjoint_left.mpr fun x hx hy => (h.apart a ha b hb hne x hx x hy).1 rfl
  simp [islandCost,card_biUnion hd,sum_add_distrib]

theorem Islands.mono (h : Islands r s F) (hs : s ⊆ t) : Islands r t F :=
  ⟨fun a ha => (h.sub a ha).trans hs,h.odd,h.apart⟩

theorem Islands.one (ha : a ⊆ s) (ho : a.card % 2 = 1) : Islands r s {a} := by
  refine ⟨?_,?_,?_⟩ <;> simp [ha,ho]

theorem Islands.merge [DecidableEq V] (h : Islands r s F) (k : Islands r t G)
    (hc : ∀ x ∈ F.biUnion id, ∀ y ∈ G.biUnion id, x ≠ y ∧ ¬r x y)
    (hr : ∀ ⦃x y⦄, r x y → r y x) :
    Islands r (s ∪ t) (F ∪ G) ∧ Disjoint F G := by
  have hd : Disjoint F G := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨v,hv⟩ := h.nonempty ha
    exact (hc v (mem_biUnion.mpr ⟨a,ha,hv⟩) v (mem_biUnion.mpr ⟨a,hb,hv⟩)).1 rfl
  refine ⟨⟨?_,?_,?_⟩,hd⟩
  · intro a ha
    exact (mem_union.mp ha).elim (fun h₁ => (h.sub a h₁).trans subset_union_left)
      (fun h₂ => (k.sub a h₂).trans subset_union_right)
  · intro a ha
    exact (mem_union.mp ha).elim (h.odd a) (k.odd a)
  intro a ha b hb hne x hx y hy
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact h.apart a ha b hb hne x hx y hy
  · exact hc x (mem_biUnion.mpr ⟨a,ha,hx⟩) y (mem_biUnion.mpr ⟨b,hb,hy⟩)
  · have := hc y (mem_biUnion.mpr ⟨b,hb,hy⟩) x (mem_biUnion.mpr ⟨a,ha,hx⟩)
    exact ⟨Ne.symm this.1,fun he => this.2 (hr he)⟩
  · exact k.apart a ha b hb hne x hx y hy

/-- The largest odd subset of a nonempty set has cost no smaller than its order. -/
theorem odd_part [DecidableEq V] (hs : s.Nonempty) : ∃ a ⊆ s, a.card % 2 = 1 ∧ s.card ≤ a.card + 1 := by
  by_cases h : s.card % 2 = 1
  · exact ⟨s,Subset.rfl,h,by omega⟩
  obtain ⟨v,hv⟩ := hs
  have hp := card_pos.mpr (show s.Nonempty from ⟨v,hv⟩)
  exact ⟨s.erase v,erase_subset _ _,by rw [card_erase_of_mem hv];omega,
    by rw [card_erase_of_mem hv];omega⟩

end
end RailBridge.SixBlock
