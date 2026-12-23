import TerminalSearch.TierCount

/-!
# The cost of one search level
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


omit [Fintype V] in
theorem contact_count (g : E → V × V) (Q : Finset E) (W : Finset V) :
    (∑ v ∈ W, (star g v ∩ Q).card) + (Q ∩ border g W).card =
      2 * (Q ∩ contacts g W).card := by
  have h := sum_congr (s₁ := Q) rfl fun e _ => contact_ends g W e
  rw [sum_add_distrib,← mul_sum,sum_comm] at h
  simpa only [sum_boole,filter_mem_eq_inter,inter_comm Q,Nat.cast_id] using h

/-- At this level, each edge inside the level counts twice. A link to a lower level counts once. -/
theorem tier_step (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : W ⊂ U) (hj : Joins g P U) (ht : Joins g P (U \ W)) :
    let Q := P ∩ inside g U
    let T := P ∩ inside g (U \ W)
    ∃ A R : Finset E, ∃ L : Finset (V × Finset E),
      A ⊆ Q \ T ∧ R ⊆ A ∧
      (∀ j ∈ L, j.1 ∈ W ∧ j.2 ⊆ star g j.1 ∧ j.2.card = 2 ∧ j.2 ⊆ A) ∧
      (∀ i ∈ L, ∀ j ∈ L, i.1 = j.1 → i = j) ∧
      (∀ X : Finset E, EvenState g X → (∀ j ∈ L, (X ∩ j.2).Nonempty) →
        ∀ f : V → Bool, Flat g X f → Flat g R f → Flat g T f → Flat g Q f) ∧
      2 * (A.card + 2 * R.card) + (∑ v ∈ W, (star g v ∩ Q).card) ≤ 8 * W.card := by
  intro Q T
  obtain ⟨b,⟨A,R,L,hA,_,hr,hm,hu,hlink,hcount⟩,hb⟩ := tier_search hg hl hw hj
  simp only [empty_union] at hm
  refine ⟨A,R,L,hA,hr,hm,hu,?_,?_⟩
  · intro X hx hM f hX hR hT
    obtain ⟨D,hd,hc⟩ := hlink X (fun v _ => CycleMidpoint.degree_even hx v)
    have hzero : (L.filter fun j => ¬ (X ∩ j.2).Nonempty) = ∅ :=
      filter_eq_empty_iff.mpr (fun j hj => not_not.mpr (hM j hj))
    rw [hzero,card_empty] at hd
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)] at hc
    exact hc f hX hR (by simp [Flat]) hT
  have hc := erase_contacts hl P U W
  change Q \ contacts g W = T at hc
  have ht' : Joins g T (U \ W) := fun v hv u hu f hf =>
    ht v hv u hu f fun e he => hf e (mem_inter.mpr ⟨he,(mem_inter.mp he).2⟩)
  have hparts := parts_after_tier (W := W) (U := U)
    (show T ⊆ Q from hc ▸ sdiff_subset) inter_subset_right inter_subset_right ht'
  have heq := card_sdiff_add_card_inter Q (contacts g W)
  rw [hc] at heq
  have hdeg := contact_count g Q W
  change 2 * b ≤ (Q ∩ border g W).card at hb
  change A.card + 2 * R.card + searchValue g Q ≤ searchValue g T + b at hcount
  unfold searchValue at hcount
  omega

#print axioms contact_count
#print axioms tier_step

end
end RailBridge.Paired
