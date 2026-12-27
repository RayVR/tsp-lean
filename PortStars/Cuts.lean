import PortStars.Four
import SixBlocks.Network
import FourComplements

/-!
# Cuts through a network with unequal numbers of ports

A cut of size less than four has size at most two by parity.
Each block then has constant color, so the quotient detects the cut.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A B Z U : Finset V} {x y : E → Bool} {z : V → Bool}
    {v : V} {e : E}

/-- The tests can differ from one block to the next. -/
def PortCondition (g : E → V × V) (B : Finset V) : Prop :=
  B.card = 1 ∨
  (Separated g B ∧ ((border g B).card = 6 ∨ ((border g B).card = 4 ∧ 6 ≤ B.card))) ∨
  ∃ S T, PortBlock g B S T

theorem PortCondition.responds (h : PortCondition g B)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) : Responds g B := by
  rcases h with h|⟨hs,hb|⟨hb,hn⟩⟩|⟨S,T,h⟩
  · exact single_response g h
  · exact hs.responds hg hl hb
  · exact hs.four_responds hg hl hb hn
  exact h.responds hg hl

private theorem Separated.constant (hs : Separated g S) (f : V → Bool)
    (hc : boundary g f < 3) :
    ∃ b, ∀ v ∈ S, f v = b := by
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · exact ⟨false,by simp [h]⟩
  refine ⟨f v,fun w hw => ?_⟩
  by_contra h
  let A := S.filter fun u => f u ≠ f v
  have ha : A ⊆ S := filter_subset _ _
  have hn : A.Nonempty := ⟨w,mem_filter.mpr ⟨hw,h⟩⟩
  have hp : A ≠ S := fun he => (mem_filter.mp (show v ∈ A from he.symm ▸ hv)).2 rfl
  have ht : across g S A ⊆ changes g f := by
    intro e he
    obtain ⟨h₁,h₂,h₃⟩ := mem_across.mp he
    exact mem_filter.mpr ⟨mem_univ _,fun heq => h₃ (by simp [A,heq,h₁,h₂])⟩
  have := (hs.three ha hn hp).trans (card_le_card ht)
  rw [changes_bool] at this
  omega

private theorem PortCondition.constant (h : PortCondition g B)
    (f : V → Bool) (hc : boundary g f < 3) :
    ∃ b, ∀ v ∈ B, f v = b := by
  rcases h with h|⟨hs,_⟩|⟨S,T,h⟩
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h
    exact ⟨f v,by simp⟩
  · exact hs.constant f hc
  obtain ⟨b,hb⟩ := h.separation.constant f hc
  refine ⟨b,fun v hv => ?_⟩
  by_cases hv' : v ∈ S
  · exact hb _ hv'
  by_contra hn
  have ht : spokes g S v ⊆ changes g f := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases spoke_ends hv' he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,hb _ h₂]
      exact hn
    rw [h₁,hb _ h₂]
    exact Ne.symm hn
  have := (h.links v (mem_sdiff.mpr ⟨hv,hv'⟩)).trans (card_le_card ht)
  rw [changes_bool] at this
  omega

variable {I : Type} [Fintype V] [Fintype I] [DecidableEq I] {l : V → I}

theorem TwoSpanningCircuits.cuts (h : TwoSpanningCircuits g) (A : Finset V)
    (hn : A.Nonempty) (hp : A ≠ univ) : 4 ≤ (border g A).card := by
  obtain ⟨X,hx,he,hy,he'⟩ := h
  have := connected_border_pos hx A hn hp
  have := connected_border_pos hy A hn hp
  obtain ⟨a,ha⟩ := even_inter_border he A
  obtain ⟨b,hb⟩ := even_inter_border he' A
  have hsum := card_sdiff_add_card_inter (border g A) X
  rw [sdiff_eq_inter_compl,inter_comm _ Xᶜ,inter_comm _ X] at hsum
  omega

/-- No additional cut test on the expanded graph is necessary. -/
theorem port_quartic (hd : ∀ v, (star g v).card = 4)
    (h : ∀ i, PortCondition g (block l i))
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      4 ≤ (border (Prod.map l l ∘ g) A).card) : Quartic g := by
  refine ⟨hd,fun f hf => ?_⟩
  by_contra! ht
  have hc : boundary g f < 3 := by
    have he := quartic_border_even g (univ.filter fun v => f v = true) (fun v _ => hd v)
    rw [card_border_boundary,show (fun v => decide (v ∈ univ.filter fun v => f v = true)) =
      f by funext v; simp] at he
    obtain ⟨a,ha⟩ := he
    omega
  choose b hb using fun i => (h i).constant f hc
  have hf' : f = b ∘ l := funext fun v => hb _ v (mem_block.mpr rfl)
  obtain ⟨u,v,hne⟩ := hf
  let A := univ.filter fun i => b i = f u
  have hu : l u ∈ A := mem_filter.mpr ⟨mem_univ _,(hb _ u (mem_block.mpr rfl)).symm⟩
  have hv : l v ∉ A := fun ha => hne ((hb _ v (mem_block.mpr rfl)).trans (mem_filter.mp ha).2).symm
  have hk := hcut A ⟨_,hu⟩ (fun he => hv (he.symm ▸ mem_univ _))
  have hs : border (Prod.map l l ∘ g) A ⊆ changes g f := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,fun heq => mem_border.mp he ?_⟩
    have hh : b (l (g e).1) = b (l (g e).2) := by
      rw [hf'] at heq
      exact heq
    simp [A,hh]
  have := hk.trans (card_le_card hs)
  rw [changes_bool] at this
  omega

#print axioms port_quartic

end
end RailBridge.SixBlock
