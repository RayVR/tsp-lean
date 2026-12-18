import SquarePacking

/-!
# An edge bound in each shore

The specified edges must fit in three forests on each shore.
Add the bounds for all components after a deletion.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (d : V → I × I)

theorem tree_rank_lower [Nonempty I] (hall : Connected d univ)
    (H : Finset V) (hS : ∀ S : Finset I, S.Nonempty →
      (H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S).card + 3 ≤ 3 * S.card) (A : Finset V) :
    (H \ A).card + 3 * repairRank d ∅ A ≤ 3 * repairRank d ∅ univ := by
  obtain ⟨f,hf,hr⟩ := repair_rank_labels hall ∅ A
  let B := univ.image f
  let S (i) := univ.filter fun j => f j = i
  let L := H \ A
  let g (e) := f (d e).1
  have hl (i) (hi : i ∈ B) :
      (L.filter fun v => g v = i).card + 3 ≤ 3 * (S i).card := by
    obtain ⟨j,_,he⟩ := mem_image.mp hi
    apply le_trans _ (hS (S i) ⟨j,by simp [S,he]⟩)
    apply Nat.add_le_add_right _ 3
    apply card_le_card
    intro e h
    obtain ⟨ha,he'⟩ := mem_filter.mp h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    change f (d e).1 = i at he'
    exact mem_filter.mpr ⟨hm,by simp [S,← hf e (Or.inr hn),he']⟩
  have hb : B.Nonempty := univ_nonempty.image _
  have he : L.card = ∑ i ∈ B, (L.filter fun v => g v = i).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_image_of_mem _ (mem_univ _)
  have hs : (univ : Finset I).card = ∑ i ∈ B, (S i).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_image_of_mem _ (mem_univ _)
  have hh := sum_le_sum hl
  rw [sum_add_distrib, ← he, ← mul_sum, ← hs, sum_const, smul_eq_mul] at hh
  have ht := labels_le_repair_rank (s := ∅) (P := univ) hall id (by simp)
  rw [image_id] at ht
  change B.card - 1 = _ at hr
  change L.card + _ ≤ _
  have := card_pos.mpr hb
  omega

theorem tree_shore_lower [Nonempty I] (hall : Connected d univ)
    (H : Finset V) (hH : ∀ A, (H \ A).card + 3 * repairRank d ∅ A ≤ 3 * repairRank d ∅ univ)
    (S : Finset I) (hS : S.Nonempty) :
    (H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S).card + 3 ≤ 3 * S.card := by
  obtain ⟨i,hi⟩ := hS
  let L := H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S
  let f := fun j => if j ∈ S then i else j
  have hsub : insert i Sᶜ ⊆ univ.image f := by
    intro j hj
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · simp [f,hi]
    simp [f,mem_compl.mp hj]
  have hbound := card_le_card hsub
  rw [card_insert_of_not_mem (by simpa using hi),card_compl] at hbound
  have hr := labels_le_repair_rank (s := ∅) (P := Lᶜ) hall f (by
    intro e he
    have h : e ∈ L := by simpa using he
    simp [f,(mem_filter.mp h).2])
  obtain ⟨g,_,hg⟩ := repair_rank_labels hall ∅ univ
  have hcount := card_image_le (f := g) (s := univ)
  have hh := hH Lᶜ
  have hL : H \ Lᶜ = L := by
    ext v
    simp [L]
  rw [hL] at hh
  rw [card_univ] at hcount
  change L.card + 3 ≤ _
  have hp := Fintype.card_pos (α := I)
  omega

#print axioms tree_rank_lower
#print axioms tree_shore_lower

end RailBridge
