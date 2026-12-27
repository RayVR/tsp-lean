import SixBlocks.Tails
import SixBlocks.OneConflict

/-!
# Four assignments at one city

Omit one edge that touches the block. At a city away from that edge,
assign all four edges to the city. Assign two to each other city.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {R : Finset E} {u : V}

theorem SixShore.assign (hs : SixShore g S) (hg : Quartic g)
    (hb : (border g S).card = 6) (hr : R ⊆ contacts g S) (hc : R.card = 1)
    (hu : u ∈ S) (he : Disjoint (star g u) R) :
    let P := contacts g S \ R
    ∃ t : E → V, (∀ a ∈ P, t a ∈ S ∧ a ∈ star g (t a)) ∧
      ∀ v ∈ S, (P.filter fun a => t a = v).card =
        2 + if u = v then 2 else 0 := by
  let d (v : V) := 2 + if u = v then 2 else 0
  have hd (A : Finset V) : (∑ v ∈ A, d v) =
      2 * A.card + if u ∈ A then 2 else 0 := by
    simp [d,sum_add_distrib,sum_ite_eq,mul_comm]
  apply tails g (contacts g S \ R) d
  · have := quartic_contacts g S (fun v _ => hg.degree v)
    rw [hd,card_sdiff hr,if_pos hu]
    omega
  intro A ha
  have hq := quartic_contacts g A (fun v _ => hg.degree v)
  have heq : (contacts g S \ R) ∩ contacts g A = contacts g A \ R := by
    have hsub : contacts g A ⊆ contacts g S := biUnion_subset_biUnion_of_subset_left _ ha
    ext i
    simp only [mem_inter,mem_sdiff]
    have h : i ∈ contacts g A → i ∈ contacts g S := fun hi => hsub hi
    tauto
  rw [hd,heq]
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp
  have hp := card_sdiff_add_card_inter (contacts g A) R
  have hl := card_le_card (show contacts g A ∩ R ⊆ R from inter_subset_right)
  have hw := hs.width hg ha hne
  by_cases h : u ∈ A
  · rw [if_pos h]
    by_cases h₂ : 2 ≤ A.card
    · have := hs A ha h₂
      omega
    have hv : A = {u} := eq_singleton_iff_unique_mem.mpr ⟨h,fun v hv =>
      card_le_one.mp (by omega : A.card ≤ 1) _ hv _ h⟩
    have he' : contacts g A ∩ R = ∅ := by
      simpa [hv,contacts] using disjoint_iff_inter_eq_empty.mp he
    rw [he',card_empty] at hp
    omega
  rw [if_neg h]
  omega

#print axioms SixShore.assign

end
end RailBridge.SixBlock
