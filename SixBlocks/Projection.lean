import RankSplice
import TripleLines.Passage
import RepairLaw

/-!
# The component deficit under contraction

Keep the original edge names. An internal edge becomes a loop.
The cost of a test splits into a quotient cost and internal costs.
This count does not require a connected row on the quotient.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

omit [DecidableEq V] in
private theorem contract_parts {Y : Type} [DecidableEq Y]
    (hl : Function.Surjective l) (hc : Connected (Prod.map l l ∘ g) univ)
    (X Q : Finset E) (B : Finset I) (f : V → Y)
    (hf : ∀ e, e ∈ X ∨ e ∉ Q → l (g e).1 ≠ l (g e).2 → f (g e).1 = f (g e).2)
    (hb : ∀ v w, l v = l w → l v ∉ B → f v = f w) :
    deficit f ≤ repairRank (Prod.map l l ∘ g) X Q +
      ∑ i ∈ B, (((block l i).image f).card - 1) := by
  classical
  induction B using Finset.induction generalizing Y with
  | empty =>
    let w := Function.surjInv hl
    let h := f ∘ w
    have he (v) : h (l v) = f v := hb _ _ (Function.surjInv_eq hl _) (by simp)
    have hsub : univ.image f ⊆ univ.image h := by
      refine image_subset_iff.mpr fun v _ => ?_
      exact mem_image.mpr ⟨_,mem_univ (l v),he v⟩
    rw [sum_empty,add_zero]
    refine (Nat.sub_le_sub_right (card_le_card hsub) 1).trans (labels_le_repair_rank hc h ?_)
    intro e hx
    change h (l (g e).1) = h (l (g e).2)
    by_cases hh : l (g e).1 = l (g e).2
    · rw [hh]
    rw [he,he]
    exact hf e hx hh
  | @insert i B hi ih =>
    let j : block l i → V := Subtype.val
    obtain ⟨v,hv⟩ := hl i
    have hr := fuseLabels_rank j id (fun v => Or.inr ⟨v,rfl⟩)
      ⟨⟨v,mem_block.mpr hv⟩,v,rfl⟩ f
    have ha : univ.image (f ∘ j) = (block l i).image f := by
      ext y
      simp [j]
    rw [ha,Function.comp_id] at hr
    have he : deficit f = ((block l i).image f).card - 1 + deficit (fuseLabels j f) := by
      unfold deficit
      exact_mod_cast hr
    have hm (a b) (h : f a = f b) : fuseLabels j f a = fuseLabels j f b := by
      simp only [fuseLabels,h]
    have hh := ih (fuseLabels j f) (fun e hx hn => hm _ _ (hf e hx hn)) (by
      intro a b hab hn
      by_cases h : l a = i
      · exact (fuseLabels_same j f ⟨a,mem_block.mpr h⟩).trans
          (fuseLabels_same j f ⟨b,mem_block.mpr (hab.symm.trans h)⟩).symm
      exact hm _ _ (hb a b hab (by simp [hn,h])))
    have hle (a : I) (_ : a ∈ B) :
        ((block l a).image (fuseLabels j f)).card - 1 ≤ ((block l a).image f).card - 1 := by
      let φ (t : Y) := if t ∈ univ.image (f ∘ j) then none else some t
      have h : ((block l a).image (fuseLabels j f)).card ≤ ((block l a).image f).card := by
        change ((block l a).image (φ ∘ f)).card ≤ _
        rw [← image_image]
        exact card_image_le
      omega
    have := sum_le_sum hle
    rw [sum_insert hi]
    omega

omit [DecidableEq V] in
/-- Charge a difference on two blocks to the quotient. Charge the other
differences to edges of the corresponding induced subgraphs. -/
theorem contract_price {Y : Type} [DecidableEq Y]
    (hl : Function.Surjective l) (hc : Connected (Prod.map l l ∘ g) univ)
    (X P : Finset E) (f : V → Y)
    (hf : ∀ e, e ∈ X ∨ e ∉ P → l (g e).1 ≠ l (g e).2 → f (g e).1 = f (g e).2) :
    deficit f ≤ repairRank (Prod.map l l ∘ g) X (P ∩ changes g l) +
      ∑ i, (((block l i).image f).card - 1) := by
  refine contract_parts hl hc _ _ _ f (fun e he hn => hf e ?_ hn) (by simp)
  exact he.imp_right fun h hp => h (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ e,hn⟩⟩)

#print axioms contract_price

theorem internal_count {M : Type} [AddCommMonoid M] (g : E → V × V) (l : V → I)
    (P : Finset E) (z : E → M) :
    (∑ i, ∑ e ∈ inside g (block l i) ∩ P, z e) + (∑ e ∈ P ∩ changes g l, z e) =
      ∑ e ∈ P, z e := by
  simp only [inter_comm _ P,← filter_mem_eq_inter,sum_filter]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : l (g e).1 = l (g e).2
  · simp [changes,h,sum_ite_eq]
  rw [if_pos (show e ∈ changes g l from mem_filter.mpr ⟨mem_univ _,h⟩)]
  refine (congrArg (· + z e) ?_).trans (zero_add _)
  refine sum_eq_zero fun i _ => if_neg ?_
  simp only [mem_inside,mem_block]
  exact fun hx => h (hx.1.trans hx.2.symm)

#print axioms internal_count

end
end RailBridge.SixBlock
