import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card

/-!
# Local conditions for a cycle exchange at a star
-/

namespace RailBridge.Paired
open Finset
open scoped symmDiff

variable {E : Type} [DecidableEq E] {X Y S C : Finset E}

/-- The value is one exactly when the row misses the star. -/
def missing (X S : Finset E) : ℕ := if (X ∩ S).card = 0 then 1 else 0

private theorem inter_symmDiff (A B T : Finset E) :
    (A ∆ B) ∩ T = (A ∩ T) ∆ (B ∩ T) := by
  ext e
  simp only [mem_inter, mem_symmDiff]
  tauto

private theorem inter_eq_of_toggle_empty {A B T : Finset E}
    (h : ((A ∆ B) ∩ T).card = 0) : A ∩ T = B ∩ T := by
  rw [card_eq_zero, inter_symmDiff] at h
  exact symmDiff_eq_empty.mp h

private theorem toggle_empty_of_inter_eq {A B T : Finset E}
    (h : A ∩ T = B ∩ T) : ((A ∆ B) ∩ T).card = 0 := by
  rw [card_eq_zero, inter_symmDiff, h]
  simp

private theorem inter_subset_symmDiff_inter (hC : C ⊆ X ∆ Y) :
    C ∩ S ⊆ (X ∩ S) ∆ (Y ∩ S) := by
  intro e he
  have heC := hC (mem_inter.mp he).1
  have heS := (mem_inter.mp he).2
  simpa only [mem_symmDiff, mem_inter, heS, and_true] using heC

private theorem disjoint_of_inter_eq_symmDiff (hC : C ⊆ X ∆ Y)
    (hEq : X ∩ S = C ∩ S) : Disjoint (X ∩ S) (Y ∩ S) := by
  apply disjoint_left.mpr
  intro e heX heY
  have heC : e ∈ C ∩ S := hEq ▸ heX
  have heD := inter_subset_symmDiff_inter (X := X) (Y := Y) (S := S) hC heC
  rcases mem_symmDiff.mp heD with h | h
  · exact h.2 heY
  · exact h.2 heX

private theorem not_both_toggle_empty (hC : C ⊆ X ∆ Y)
    (hne : X ∩ S ≠ ∅ ∨ Y ∩ S ≠ ∅) :
    ¬ (((X ∆ C) ∩ S).card = 0 ∧ ((Y ∆ C) ∩ S).card = 0) := by
  rintro ⟨hX, hY⟩
  have hXT := inter_eq_of_toggle_empty hX
  have hYT := inter_eq_of_toggle_empty hY
  have hXY : X ∩ S = Y ∩ S := hXT.trans hYT.symm
  have hTsub := inter_subset_symmDiff_inter (X := X) (Y := Y) (S := S) hC
  have hT0 : C ∩ S = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    have heD := hTsub he
    rw [hXY, symmDiff_self] at heD
    simp at heD
  exact hne.elim (fun h => h (hXT.trans hT0)) (fun h => h (hYT.trans hT0))

private theorem missing_sum_le_one {A B T : Finset E}
    (h : ¬ ((A ∩ T).card = 0 ∧ (B ∩ T).card = 0)) :
    missing A T + missing B T ≤ 1 := by
  unfold missing
  split_ifs <;> simp_all

private theorem missing_sum_le_two {A B T : Finset E} :
    missing A T + missing B T ≤ 2 := by
  unfold missing
  split_ifs <;> omega

/-- One marked exchange pair prevents an increase in the number of missed rows. -/
theorem exchange_star (hd : S.card ≤ 4) (hx : Even (X ∩ S).card)
    (hy : Even (Y ∩ S).card) :
    ∃ M : Finset E, (M = ∅ ∨ M ⊆ (X ∆ Y) ∩ S ∧ M.card = 2) ∧
      ∀ C ⊆ X ∆ Y, Even (C ∩ S).card → Even (C ∩ M).card →
        missing (X ∆ C) S + missing (Y ∆ C) S ≤ missing X S + missing Y S := by
  by_cases hX0 : X ∩ S = ∅
  · by_cases hY0 : Y ∩ S = ∅
    · refine ⟨∅, Or.inl rfl, ?_⟩
      intro C _ _ _
      have hle := missing_sum_le_two (A := X ∆ C) (B := Y ∆ C) (T := S)
      have hrhs : missing X S + missing Y S = 2 := by
        simp [missing, hX0, hY0]
      rw [hrhs]
      exact hle
    · refine ⟨∅, Or.inl rfl, ?_⟩
      intro C hC _ _
      have hn := not_both_toggle_empty (X := X) (Y := Y) (S := S) hC (.inr hY0)
      have hle := missing_sum_le_one hn
      have hYcard : (Y ∩ S).card ≠ 0 :=
        card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hY0)
      have hrhs : missing X S + missing Y S = 1 := by
        simp [missing, hX0, hYcard]
      rw [hrhs]
      exact hle
  · by_cases hY0 : Y ∩ S = ∅
    · refine ⟨∅, Or.inl rfl, ?_⟩
      intro C hC _ _
      have hn := not_both_toggle_empty (X := X) (Y := Y) (S := S) hC (.inl hX0)
      have hle := missing_sum_le_one hn
      have hXcard : (X ∩ S).card ≠ 0 :=
        card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hX0)
      have hrhs : missing X S + missing Y S = 1 := by
        simp [missing, hY0, hXcard]
      rw [hrhs]
      exact hle
    · by_cases hdis : Disjoint (X ∩ S) (Y ∩ S)
      · obtain ⟨x, hxS⟩ := nonempty_iff_ne_empty.mpr hX0
        obtain ⟨y, hyS⟩ := nonempty_iff_ne_empty.mpr hY0
        have hpairs : (X ∩ S).card = 2 ∧ (Y ∩ S).card = 2 := by
          have hsub : (X ∩ S) ∪ (Y ∩ S) ⊆ S :=
            union_subset inter_subset_right inter_subset_right
          have hle := (card_le_card hsub).trans hd
          rw [card_union_of_disjoint hdis] at hle
          obtain ⟨m, hm⟩ := hx
          obtain ⟨n, hn⟩ := hy
          have hXpos := card_pos.mpr ⟨x, hxS⟩
          have hYpos := card_pos.mpr ⟨y, hyS⟩
          omega
        have hxy : x ≠ y := by
          intro h
          subst y
          exact (disjoint_left.mp hdis hxS hyS).elim
        have hxY : x ∉ Y := by
          intro hxY
          exact disjoint_left.mp hdis hxS
            (mem_inter.mpr ⟨hxY, (mem_inter.mp hxS).2⟩)
        have hyX : y ∉ X := by
          intro hyX
          exact disjoint_left.mp hdis
            (mem_inter.mpr ⟨hyX, (mem_inter.mp hyS).2⟩) hyS
        have hMsub : {x, y} ⊆ (X ∆ Y) ∩ S := by
          intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_inter.mpr ⟨mem_symmDiff.mpr (.inl ⟨(mem_inter.mp hxS).1, hxY⟩),
              (mem_inter.mp hxS).2⟩
          · exact mem_inter.mpr ⟨mem_symmDiff.mpr (.inr ⟨(mem_inter.mp hyS).1, hyX⟩),
              (mem_inter.mp hyS).2⟩
        refine ⟨{x, y}, Or.inr ⟨hMsub, card_pair hxy⟩, ?_⟩
        intro C hC _ hCM
        have hXC : ((X ∆ C) ∩ S).card ≠ 0 := by
          intro hzero
          have hEq := inter_eq_of_toggle_empty hzero
          have hxC : x ∈ C := (mem_inter.mp (hEq ▸ hxS)).1
          have hyC : y ∉ C := by
            intro hyC
            have hyT : y ∈ C ∩ S := mem_inter.mpr ⟨hyC, (mem_inter.mp hyS).2⟩
            exact hyX (mem_inter.mp (hEq.symm ▸ hyT)).1
          have hset : C ∩ {x, y} = {x} := by
            ext e
            simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨heC, rfl | rfl⟩
              · rfl
              · exact (hyC heC).elim
            · rintro rfl
              exact ⟨hxC, Or.inl rfl⟩
          rw [hset, card_singleton] at hCM
          obtain ⟨n, hn⟩ := hCM
          omega
        have hYC : ((Y ∆ C) ∩ S).card ≠ 0 := by
          intro hzero
          have hEq := inter_eq_of_toggle_empty hzero
          have hyC : y ∈ C := (mem_inter.mp (hEq ▸ hyS)).1
          have hxC : x ∉ C := by
            intro hxC
            have hxT : x ∈ C ∩ S := mem_inter.mpr ⟨hxC, (mem_inter.mp hxS).2⟩
            exact hxY (mem_inter.mp (hEq.symm ▸ hxT)).1
          have hset : C ∩ {x, y} = {y} := by
            ext e
            simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨heC, rfl | rfl⟩
              · exact (hxC heC).elim
              · rfl
            · rintro rfl
              exact ⟨hyC, Or.inr rfl⟩
          rw [hset, card_singleton] at hCM
          obtain ⟨n, hn⟩ := hCM
          omega
        have hXcard : (X ∩ S).card ≠ 0 :=
          card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hX0)
        have hYcard : (Y ∩ S).card ≠ 0 :=
          card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hY0)
        simp [missing, hXC, hYC, hXcard, hYcard]
      · refine ⟨∅, Or.inl rfl, ?_⟩
        intro C hC _ _
        have hXC : ((X ∆ C) ∩ S).card ≠ 0 := by
          intro hzero
          exact hdis (disjoint_of_inter_eq_symmDiff hC (inter_eq_of_toggle_empty hzero))
        have hswap : C ⊆ Y ∆ X := by
          rw [symmDiff_comm]
          exact hC
        have hYC : ((Y ∆ C) ∩ S).card ≠ 0 := by
          intro hzero
          exact hdis
            (disjoint_of_inter_eq_symmDiff hswap
              (inter_eq_of_toggle_empty hzero)).symm
        have hXcard : (X ∩ S).card ≠ 0 :=
          card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hX0)
        have hYcard : (Y ∩ S).card ≠ 0 :=
          card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hY0)
        simp [missing, hXC, hYC, hXcard, hYcard]

/-- A two-edge transfer strictly removes a zero-to-four imbalance. -/
theorem exchange_star_strict (hx : (X ∩ S).card = 0) (hy : (Y ∩ S).card = 4)
    (hc : C ⊆ X ∆ Y) (ht : (C ∩ S).card = 2) :
    missing (X ∆ C) S + missing (Y ∆ C) S < missing X S + missing Y S := by
  have hx0 : X ∩ S = ∅ := card_eq_zero.mp hx
  have hTsub : C ∩ S ⊆ Y ∩ S := by
    intro e he
    have hsub := inter_subset_symmDiff_inter (X := X) (Y := Y) (S := S) hc he
    simpa [hx0, mem_symmDiff] using hsub
  have hxc : ((X ∆ C) ∩ S).card = 2 := by
    rw [inter_symmDiff]
    have hset : (∅ : Finset E) ∆ (C ∩ S) = C ∩ S := by
      ext e
      simp [mem_symmDiff]
    rw [hx0, hset, ht]
  have hyc : ((Y ∆ C) ∩ S).card = 2 := by
    rw [inter_symmDiff]
    have hset : (Y ∩ S) ∆ (C ∩ S) = (Y ∩ S) \ (C ∩ S) := by
      ext e
      simp only [mem_symmDiff, mem_sdiff]
      constructor
      · rintro (h | h)
        · exact h
        · exact (h.2 (hTsub h.1)).elim
      · exact Or.inl
    rw [hset, card_sdiff hTsub, hy, ht]
  simp [missing, hx, hy, hxc, hyc]

#print axioms exchange_star
#print axioms exchange_star_strict

end RailBridge.Paired
