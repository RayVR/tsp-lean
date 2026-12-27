import SixBlocks.Independent
import TerminalSearch.Expansion

/-!
# Minimal shores of width six

A smaller shore of width six and order at least five is minimal here
if no proper subset of order at least three has width six.
Two such shores coincide or are disjoint. If the intersection has
at most two cities, both differences have at least three.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S T : Finset V}

def Minimal (g : E → V × V) (S : Finset V) : Prop :=
  5 ≤ S.card ∧ 2 * S.card ≤ Fintype.card V ∧ (border g S).card = 6 ∧
    ∀ A ⊂ S, 3 ≤ A.card → (border g A).card ≠ 6

omit [DecidableEq E] in
private theorem right_cut (hs : Minimal g S) (h6 : SixCuts g)
    (ha : 2 ≤ (S \ T).card) (hb : 2 ≤ (T \ S).card) (ht : Minimal g T) :
    (border g (S \ T)).card = 6 := by
  have h := border_submod g S Tᶜ
  rw [border_compl,← border_compl _ (S ∪ Tᶜ),
    show (S ∪ Tᶜ)ᶜ = T \ S by ext; simp; tauto,
    show S ∩ Tᶜ = S \ T by ext; simp] at h
  have hA : 6 ≤ (border g (S \ T)).card := by
    rw [card_border_boundary]
    exact h6 _ ha (hb.trans (card_le_card (by intro; simp; tauto)))
  have hB : 6 ≤ (border g (T \ S)).card := by
    rw [card_border_boundary]
    exact h6 _ hb (ha.trans (card_le_card (by intro; simp; tauto)))
  have := hs.2.2.1
  have := ht.2.2.1
  omega

omit [DecidableEq E] in
theorem Minimal.unique (hs : Minimal g S) (ht : Minimal g T) (h6 : SixCuts g)
    {v : V} (hv : v ∈ S) (hv' : v ∈ T) : S = T := by
  have hs' := hs.1
  have ht' := ht.1
  have hi : 3 ≤ (S ∩ T).card := by
    by_contra! hn
    have := card_sdiff_add_card_inter S T
    have h := card_sdiff_add_card_inter T S
    rw [inter_comm] at h
    have hp : S \ T ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 hv'⟩
    exact hs.2.2.2 _ hp (by omega) (right_cut hs h6 (by omega) (by omega) ht)
  have hn : (S ∩ T).card ≤ (S ∪ T)ᶜ.card := by
    have := card_union_add_card_inter S T
    have := hs.2.1
    have := ht.2.1
    rw [card_compl]
    omega
  have hU : 6 ≤ (border g (S ∪ T)).card := by
    rw [card_border_boundary]
    exact h6 _ (hs'.trans' (by decide) |>.trans (card_le_card subset_union_left)) (by omega)
  have hI : 6 ≤ (border g (S ∩ T)).card := by
    rw [card_border_boundary]
    apply h6 _ (by omega)
    have := card_le_card (show S ∩ T ⊆ S ∪ T by intro; simp; tauto)
    rw [card_compl] at hn ⊢
    omega
  have h : (border g (S ∩ T)).card = 6 := by
    have := border_submod g S T
    have := hs.2.2.1
    have := ht.2.2.1
    omega
  have ha : S ⊆ S ∩ T := by
    by_contra hn'
    exact hs.2.2.2 _ ⟨inter_subset_left,hn'⟩ hi h
  have hb : T ⊆ S ∩ T := by
    by_contra hn'
    exact ht.2.2.2 _ ⟨inter_subset_right,hn'⟩ hi h
  exact Subset.antisymm (ha.trans inter_subset_right) (hb.trans inter_subset_left)

#print axioms Minimal.unique

end
end RailBridge.SixBlock.Cover
