import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Positions for a list of binary comparisons

For two sets, a selection of half the positions can round up within each set.
One spare position permits rounding down in the two sets at once.
-/

namespace RailBridge.Signs

open Finset

variable {I : Type} [DecidableEq I] {s : Finset I} {r n : ℕ}

private lemma one_mark (b : Finset I) (hr : r ≤ 1) (h : 2 * n ≤ s.card + r) :
    ∃ u ⊆ s, u.card = n ∧ 2 * (u ∩ b).card ≤ (s ∩ b).card + r := by
  rcases le_total n (s \ b).card with hn|hn
  · obtain ⟨u,hu,he⟩ := exists_subset_card_eq hn
    have hd : u ∩ b = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro i hi
      obtain ⟨hi',hib⟩ := mem_inter.mp hi
      exact (mem_sdiff.mp (hu hi')).2 hib
    exact ⟨u,hu.trans sdiff_subset,he,by simp [hd]⟩
  obtain ⟨u,hu,hs,he⟩ := exists_subsuperset_card_eq sdiff_subset hn (show n ≤ s.card by omega)
  have hl : s \ b ⊆ u \ b := fun i hi => mem_sdiff.mpr ⟨hu hi,(mem_sdiff.mp hi).2⟩
  have := card_le_card hl
  have := card_sdiff_add_card_inter s b
  have := card_sdiff_add_card_inter u b
  exact ⟨u,hs,he,by omega⟩

theorem two_marks (a b : Finset I) (hr : r ≤ 1) (h : 2 * n + 1 ≤ s.card + r) :
    ∃ u ⊆ s, u.card = n ∧ 2 * (u ∩ a).card ≤ (s ∩ a).card + r ∧
      2 * (u ∩ b).card ≤ (s ∩ b).card + r := by
  let j := min n ((s ∩ a).card / 2)
  have hp := card_sdiff_add_card_inter s a
  obtain ⟨u,hu,he,hb⟩ := one_mark (s := s ∩ a) (n := j) (r := 0) b (by decide)
    (by unfold j; omega)
  obtain ⟨v,hv,hf,hc⟩ := one_mark (s := s \ a) (n := n - j) b hr (by unfold j; omega)
  have hd : Disjoint u v := by
    rw [disjoint_left]
    exact fun i hi hvi => (mem_sdiff.mp (hv hvi)).2 (mem_inter.mp (hu hi)).2
  have ha : (u ∪ v) ∩ a ⊆ u := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    exact (mem_union.mp h₁).resolve_right fun hvi => (mem_sdiff.mp (hv hvi)).2 h₂
  refine ⟨u ∪ v,union_subset (hu.trans inter_subset_left) (hv.trans sdiff_subset),?_,?_,?_⟩
  · rw [card_union_of_disjoint hd]
    unfold j at *
    omega
  · have := card_le_card ha
    unfold j at *
    omega
  · have eq : ((s ∩ a) ∩ b).card + ((s \ a) ∩ b).card = (s ∩ b).card := by
      have h₁ : (s ∩ a) ∩ b = (s ∩ b) ∩ a := by ext; simp; tauto
      have h₂ : (s \ a) ∩ b = (s ∩ b) \ a := by ext; simp; tauto
      rw [h₁,h₂,card_inter_add_card_sdiff]
    rw [union_inter_distrib_right]
    have := card_union_le (u ∩ b) (v ∩ b)
    omega

theorem three_marks [Fintype I] (a b c : Finset I) (hn : Fintype.card I = 3 * n)
    (ha : a.card % 2 = 0) :
    ∃ u : Finset I, u.card = n ∧ 2 * (u ∩ a).card ≤ a.card ∧
      2 * (u ∩ b).card ≤ b.card ∧ 2 * (u ∩ c).card ≤ c.card := by
  by_cases hz : n = 0
  · exact ⟨∅,by simp [hz]⟩
  obtain ⟨s,hs,hm⟩ : ∃ s : Finset I, 2 * n + 1 ≤ s.card ∧
      ∀ u ⊆ s, u.card = n → 2 * (u ∩ a).card ≤ a.card := by
    by_cases h : 2 * n ≤ a.card
    · refine ⟨univ,by rw [card_univ]; omega,fun u _ hu => ?_⟩
      have := card_le_card (show u ∩ a ⊆ u from inter_subset_left)
      omega
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq (show a.card / 2 ≤ a.card by omega)
    refine ⟨univ \ t,?_,fun u hu _ => ?_⟩
    · rw [card_sdiff (subset_univ _),card_univ]
      omega
    · have hs : u ∩ a ⊆ a \ t := fun i hi =>
        mem_sdiff.mpr ⟨(mem_inter.mp hi).2,(mem_sdiff.mp (hu (mem_inter.mp hi).1)).2⟩
      have hl := card_le_card hs
      rw [card_sdiff ht] at hl
      omega
  obtain ⟨u,hu,he,hb,hc⟩ := two_marks (s := s) (n := n) (r := 0) b c (by decide) hs
  exact ⟨u,he,hm u hu he,hb.trans (card_le_card inter_subset_right),
    hc.trans (card_le_card inter_subset_right)⟩

#print axioms three_marks

end RailBridge.Signs
