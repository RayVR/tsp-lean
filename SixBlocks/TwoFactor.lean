import SixBlocks.OneConflict

/-!
# An exact criterion for a prescribed two-factor
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {x : E → Bool} {z : V → Bool} {e : E}

theorem complement_degree (hg : Quartic g) (x : E → Bool) (v : V) (b : Bool) :
    (star g v ∩ color x b).card + (star g v ∩ color x (!b)).card = 4 := by
  rw [← hg.degree v,← filter_mem_eq_inter,← filter_mem_eq_inter,
    card_filter,card_filter,← sum_add_distrib]
  refine (sum_congr rfl (g := fun _ => 1) fun e _ => ?_).trans (by simp)
  cases b <;> cases hx : x e <;> simp [color,hx]

theorem unforced_degree (hg : Quartic g) {y : E → Bool} {v : V}
    (h : (star g v ∩ color y true).card = 2) (b : Bool) :
    (star g v ∩ color y b).card = 2 := by
  cases b
  · have hc := complement_degree hg y v false
    simp only [Bool.not_false] at hc
    omega
  exact h

/-- Each edge without a conflict supplies a preferred incidence. -/
theorem preferred_count (hg : Quartic g) (hb : (border g S).card = 6)
    {y : E → Bool} (hy : ∀ e ∈ border g S, y e = x e) (z : V → Bool) :
    2 * S.card + 3 ≤ (conflicts g S x z).card +
      ∑ v ∈ S, ((star g v ∩ color y (z v)) \ conflicts g S x z).card := by
  let R := conflicts g S x z
  let T v := (star g v ∩ color y (z v)) \ R
  have hu : contacts g S ⊆ R ∪ S.biUnion T := by
    intro e he
    by_cases hr : e ∈ R
    · exact mem_union_left _ hr
    apply mem_union_right
    obtain ⟨hn,h⟩ := mem_contacts.mp he
    have ok (v) (hv : v ∈ S) (ha : e ∈ star g v) (hc : y e = z v) : e ∈ S.biUnion T :=
      mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨mem_inter.mpr ⟨ha,by simp [color,hc]⟩,hr⟩⟩
    by_cases hb : e ∈ border g S
    · have hv := pin_mem hb
      apply ok _ hv
      · exact star_ends.mpr ⟨hn,by unfold pin; split <;> simp⟩
      rw [hy e hb]
      exact Classical.byContradiction fun hne => hr ((link_conflict hb).mpr hne)
    have hi : e ∈ inside g S := by
      simp only [mem_border,not_not] at hb
      exact mem_inside.mpr (by tauto)
    have hz : z (g e).1 ≠ z (g e).2 := fun hh => hr ((internal_conflict hi).mpr hh)
    by_cases h₁ : y e = z (g e).1
    · exact ok _ (mem_inside.mp hi).1 (star_ends.mpr ⟨hn,Or.inl rfl⟩) h₁
    refine ok _ (mem_inside.mp hi).2 (star_ends.mpr ⟨hn,Or.inr rfl⟩) ?_
    rw [Bool.eq_not_of_ne h₁,Bool.eq_not_of_ne (Ne.symm hz)]
  have hc := quartic_contacts g S (fun v _ => hg.degree v)
  have ht : (contacts g S).card ≤ R.card + ∑ v ∈ S, (T v).card :=
    (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  exact le_trans (by omega) ht

theorem three_conflicts (hg : Quartic g) (hb : (border g S).card = 6)
    {y : E → Bool} (hy : ∀ e ∈ border g S, y e = x e)
    (hd : ∀ v ∈ S, (star g v ∩ color y true).card = 2) (z : V → Bool) :
    3 ≤ (conflicts g S x z).card := by
  have h := preferred_count hg hb hy z
  have hv (v) (hv : v ∈ S) :
      ((star g v ∩ color y (z v)) \ conflicts g S x z).card ≤ 2 :=
    (card_le_card sdiff_subset).trans_eq (unforced_degree hg (hd v hv) _)
  have hs := sum_le_sum hv
  rw [sum_const,smul_eq_mul] at hs
  omega

/-- Prescribed degree two is possible exactly when no preference
assignment has fewer than three conflicts. -/
theorem two_factor_iff (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : SixShore g S) (hb : (border g S).card = 6)
    (hx : Even (∑ e ∈ border g S, (x e).toNat)) :
    (∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, (star g v ∩ color y true).card = 2) ↔
    ∀ z, 3 ≤ (conflicts g S x z).card := by
  constructor
  · rintro ⟨y,hy,hd⟩ z
    exact three_conflicts hg hb hy hd z
  intro hf
  refine (factor_or_conflict hg hl hs hb hx).resolve_right ?_
  rintro ⟨z,hz⟩
  have := hf z
  omega

#print axioms two_factor_iff

end
end RailBridge.SixBlock
