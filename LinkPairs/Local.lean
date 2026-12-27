import LinkPairs.Tails

/-!
# Internal cuts pay for a prescribed imbalance

Select only links. In each block specify as many tails as heads,
with at most twelve of each kind. A small internal cut bounds
the number of link ends on its smaller side.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {p q : E → V} {A : Finset V}

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem endCount_parts (M : Finset E) (p : E → V) (ha : A ⊆ S) :
    endCount M p A + endCount M p (S \ A) = endCount M p S := by
  have he : M.filter (fun e => p e ∈ S) =
      (M.filter fun e => p e ∈ A) ∪ (M.filter fun e => p e ∈ S \ A) := by
    ext e
    have : p e ∈ A → p e ∈ S := fun h => ha h
    simp only [mem_filter,mem_union,mem_sdiff]
    tauto
  unfold endCount
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr fun e h k => (mem_sdiff.mp (mem_filter.mp k).2).2 (mem_filter.mp h).2

omit [Fintype I] in
private theorem Ends.local_count (h : Ends g M p q) (hg : Quartic g)
    (hm : M ⊆ changes g l) {i : I} (ha : A ⊆ block l i) :
    endCount M p A + (across g (block l i) A).card ≤ 4 * A.card := by
  have he : M.filter (fun e => p e ∈ A) ⊆ border g (block l i) ∩ contacts g A := by
    intro e he
    obtain ⟨he,hp⟩ := mem_filter.mp he
    have hn := (mem_filter.mp (hm he)).2
    have hv : (g e).1 ≠ (g e).2 := fun ht => hn (congrArg _ ht)
    have hw : (g e).1 ∈ A ∨ (g e).2 ∈ A := by
      rcases h e he with h|h
      · exact .inl (h.1 ▸ hp)
      exact .inr (h.1 ▸ hp)
    refine mem_inter.mpr ⟨mem_border.mpr ?_,mem_contacts.mpr ⟨hv,hw⟩⟩
    simp only [mem_block]
    intro h₁
    rcases hw with hx|hx
    · have ht := mem_block.mp (ha hx)
      exact hn (ht.trans (h₁.mp ht).symm)
    have ht := mem_block.mp (ha hx)
    exact hn ((h₁.mpr ht).trans ht.symm)
  have hf : (border g A).card ≤ 4 * A.card := by
    have hh := (card_le_card (border_contacts g A)).trans
      (show (contacts g A).card ≤ ∑ v ∈ A, (star g v).card from card_biUnion_le)
    simpa [hg.degree,mul_comm] using hh
  rw [split_border g ha] at hf
  unfold endCount
  have := card_le_card he
  omega

omit [Fintype I] in
theorem Ends.local_balance (h : Ends g M p q) (hg : Quartic g)
    (hm : M ⊆ changes g l) {i : I} (hs : Separated g (block l i))
    (he : endCount M p (block l i) = endCount M q (block l i))
    (hd : endCount M p (block l i) ≤ 12) (ha : A ⊆ block l i) :
    endCount M q A ≤ endCount M p A + (across g (block l i) A).card := by
  have hr : Ends g M q p := fun e he => (h e he).symm.imp And.symm And.symm
  have ht := endCount_parts M q ha
  have hu := endCount_parts M p ha
  have h₁ := hr.local_count hg hm ha
  have h₂ := h.local_count hg hm (show block l i \ A ⊆ block l i from sdiff_subset)
  rw [across_flip] at h₂
  rcases hs.size ha with hc|hc|hc|hc|hc
  · omega
  · omega
  · omega
  · simp [hc,endCount]
  have := Subset.antisymm ha (sdiff_eq_empty_iff_subset.mp hc)
  subst A
  omega

#print axioms Ends.local_balance

end
end RailBridge.SixBlock
