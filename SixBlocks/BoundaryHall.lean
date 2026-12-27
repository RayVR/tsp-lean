import SixBlocks.Separation
import SixBlocks.Tails

/-!
# An assignment with one exceptional port

Treat three or one of the boundary edges as incoming.
Assign each other edge that touches the block to one incident city in it.
A single incoming edge needs a city with four assignments.
Any outgoing port can supply that city.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V} {R : Finset E} {e : E}

private theorem demand_bound (hs : Separated g S) (hg : Quartic g)
    (hb : (border g S).card = 6) (hr : R ⊆ border g S)
    (hc : R.card = 3 ∨ R.card = 1) (he : e ∈ border g S \ R)
    (ha : A ⊆ S) :
    2 * (R ∩ contacts g A).card + (if R.card = 1 ∧ pin g S e ∈ A then 4 else 0) ≤
      (border g A).card := by
  have hu := card_le_card (show R ∩ contacts g A ⊆ R from inter_subset_left)
  by_cases h : A = S
  · subst A
    rw [hb]
    split <;> omega
  rcases A.eq_empty_or_nonempty with hz|hn
  · simp [hz,contacts]
  have hd := hs.three ha hn h
  have ht := split_border g ha
  obtain ⟨m,hm⟩ := quartic_border_even g A (fun v _ => hg.degree v)
  have hsub : R ∩ contacts g A ⊆ border g S ∩ contacts g A := inter_subset_inter_right hr
  have hv := card_le_card hsub
  split
  · next hh =>
      have hl : (R ∩ contacts g A).card < (border g S ∩ contacts g A).card := by
        apply card_lt_card
        refine (ssubset_iff_of_subset hsub).mpr ⟨e,?_,?_⟩
        · have hi := (mem_sdiff.mp he).1
          exact mem_inter.mpr ⟨hi,(pin_contact hi ha).mpr hh.2⟩
        exact fun hx => (mem_sdiff.mp he).2 (mem_inter.mp hx).1
      omega
  omega

theorem Separated.assign (hs : Separated g S) (hg : Quartic g)
    (hb : (border g S).card = 6) (hr : R ⊆ border g S)
    (hc : R.card = 3 ∨ R.card = 1) (he : e ∈ border g S \ R) :
    let P := contacts g S \ R
    ∃ t : E → V, (∀ a ∈ P, t a ∈ S ∧ a ∈ star g (t a)) ∧
      ∀ v ∈ S, (P.filter fun a => t a = v).card =
        2 + if R.card = 1 ∧ pin g S e = v then 2 else 0 := by
  let u := pin g S e
  let d (v : V) := 2 + if R.card = 1 ∧ u = v then 2 else 0
  have hd (A : Finset V) : (∑ v ∈ A, d v) =
      2 * A.card + if R.card = 1 ∧ u ∈ A then 2 else 0 := by
    by_cases h : R.card = 1 <;> simp [d,sum_add_distrib,h,sum_ite_eq,mul_comm]
  apply tails g (contacts g S \ R) d
  · have hu : u ∈ S := pin_mem (mem_sdiff.mp he).1
    have := quartic_contacts g S (fun v _ => hg.degree v)
    rw [hd,card_sdiff (hr.trans (border_contacts g S))]
    simp only [hu,and_true]
    split <;> omega
  intro A ha
  have h := demand_bound hs hg hb hr hc he ha
  have hq := quartic_contacts g A (fun v _ => hg.degree v)
  have heq : (contacts g S \ R) ∩ contacts g A = contacts g A \ R := by
    have hsub : contacts g A ⊆ contacts g S := biUnion_subset_biUnion_of_subset_left _ ha
    ext i
    simp only [mem_inter,mem_sdiff]
    have h : i ∈ contacts g A → i ∈ contacts g S := fun hi => hsub hi
    tauto
  rw [hd,heq]
  have hp := card_sdiff_add_card_inter (contacts g A) R
  rw [inter_comm (contacts g A) R] at hp
  unfold u
  by_cases hh : R.card = 1 ∧ pin g S e ∈ A
  · rw [if_pos hh] at h ⊢
    omega
  rw [if_neg hh] at h ⊢
  omega

#print axioms Separated.assign

end
end RailBridge.SixBlock
