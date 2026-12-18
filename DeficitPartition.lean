import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.SDiff

/-!
# Two parts of a reserve

Allocate one edge at a time. If the two choices fail, use the
intersection and union of two sets that violate the bounds.
Supermodularity then contradicts the bounds before allocation.
-/

namespace RailBridge

open Finset

variable {E : Type} [DecidableEq E]

private theorem split_bound {f : Finset E → ℕ}
    (hf : ∀ X Y Z : Finset E, X ⊆ Y →
      f (X ∪ Z) + f Y ≤ f X + f (Y ∪ Z)) (X Y : Finset E) :
    f X + f Y ≤ f (X ∩ Y) + f (X ∪ Y) := by
  simpa only [union_comm Y X, union_eq_right.mpr (show X ∩ Y ⊆ X from inter_subset_left)] using hf (X ∩ Y) Y X inter_subset_right

theorem deficit_partition
    (S : Finset E) (f g : Finset E → ℕ)
    (hf : ∀ X Y Z : Finset E, X ⊆ Y →
      f (X ∪ Z) + f Y ≤ f X + f (Y ∪ Z))
    (hg : ∀ X Y Z : Finset E, X ⊆ Y →
      g (X ∪ Z) + g Y ≤ g X + g (Y ∪ Z))
    (h : ∀ X ⊆ S, f X + g X ≤ (S \ X).card) :
    ∃ D ⊆ S, f D = 0 ∧ g (S \ D) = 0 := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    have h0 := h ∅ (empty_subset _)
    simp at h0
    exact ⟨∅, empty_subset _, h0.1, by simpa using h0.2⟩
  | @insert e S he ih =>
    have either : (∀ X ⊆ S, f (insert e X) + g X ≤ (S \ X).card) ∨
        (∀ Y ⊆ S, f Y + g (insert e Y) ≤ (S \ Y).card) := by
      by_contra hn
      push_neg at hn
      obtain ⟨⟨X, hx, hb⟩, ⟨Y, hy, hd⟩⟩ := hn
      have h₁ := split_bound hf (insert e X) Y
      have h₂ := split_bound hg X (insert e Y)
      have hx' : e ∉ X := fun h => he (hx h)
      have hy' : e ∉ Y := fun h => he (hy h)
      rw [insert_inter_of_not_mem hy', insert_union] at h₁
      rw [inter_insert_of_not_mem hx', union_insert] at h₂
      have hu := union_subset hx hy
      have hi : X ∩ Y ⊆ S := inter_subset_left.trans hx
      have ha := h (X ∩ Y) (hi.trans (subset_insert _ _))
      have hc := h (insert e (X ∪ Y)) (insert_subset_insert e hu)
      rw [card_sdiff (hi.trans (subset_insert _ _)), card_insert_of_not_mem he] at ha
      rw [card_sdiff (insert_subset_insert e hu), card_insert_of_not_mem he,
        card_insert_of_not_mem (fun h => he (hu h))] at hc
      rw [card_sdiff hx] at hb
      rw [card_sdiff hy] at hd
      have hid := card_union_add_card_inter X Y
      have hile := card_le_card hi
      have hule := card_le_card hu
      omega
    rcases either with hL | hR
    · obtain ⟨D, hd, hfd, hgd⟩ := ih (fun X => f (insert e X)) g
        (fun X Y Z hxy => by
          simpa only [insert_union] using hf _ _ Z (insert_subset_insert e hxy)) hg hL
      refine ⟨insert e D, insert_subset_insert e hd, hfd, ?_⟩
      have eq : insert e S \ insert e D = S \ D := by
        ext i
        by_cases h : i = e <;> simp [h, he]
      rw [eq, hgd]
    · obtain ⟨D, hd, hfd, hgd⟩ := ih f (fun X => g (insert e X)) hf
        (fun X Y Z hxy => by
          simpa only [insert_union] using hg _ _ Z (insert_subset_insert e hxy)) hR
      refine ⟨D, hd.trans (subset_insert _ _), hfd, ?_⟩
      have eq : insert e S \ D = insert e (S \ D) := by
        ext i
        by_cases h : i = e <;> simp [h, show e ∉ D from fun he' => he (hd he')]
      rw [eq]
      exact hgd

#print axioms deficit_partition

end RailBridge
