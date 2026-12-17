import Mathlib.Data.Finset.Max

/-!
The cardinality of a laminar family of nonempty subsets is less than two times the cardinality
of the ground set.
-/

namespace FractionalCuts

/-- The cardinality of a laminar family of nonempty subsets of `U` is less than `2 * U.card`. -/
theorem laminar_count {V : Type} [DecidableEq V] (U : Finset V) (hu : U.Nonempty)
    (L : Finset (Finset V)) (hn : ∀ S ∈ L, S.Nonempty ∧ S ⊆ U)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) : L.card < 2 * U.card := by
  induction hU : U.card using Nat.strong_induction_on generalizing U L with
  | h n ih =>
    let P : Finset (Finset V) := L.erase U
    by_cases hP : P.Nonempty
    · obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card hP
      have hSL : S ∈ L := Finset.mem_of_mem_erase hSP
      have hSneU : S ≠ U := Finset.ne_of_mem_erase hSP
      have hSnon : S.Nonempty := (hn S hSL).1
      have hSU : S ⊆ U := (hn S hSL).2
      have hSss : S ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hSU, hSneU⟩
      have hScard : S.card < U.card := Finset.card_lt_card hSss
      have hRnon : (U \ S).Nonempty := by
        obtain ⟨x, hxU, hxS⟩ := Finset.exists_of_ssubset hSss
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩
      have hsum : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSU
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSnon
      have hRcard : (U \ S).card < U.card := by omega
      let L₁ : Finset (Finset V) := P.filter fun T => T ⊆ S
      let L₂ : Finset (Finset V) := P.filter fun T => T ⊆ U \ S
      have h₁ : L₁.card < 2 * S.card := by
        refine ih S.card (hU ▸ hScard) S hSnon L₁ ?_ ?_ rfl
        · intro T hT
          have hTP : T ∈ P := (Finset.mem_filter.mp hT).1
          exact ⟨(hn T (Finset.mem_of_mem_erase hTP)).1, (Finset.mem_filter.mp hT).2⟩
        · intro A hA B hB
          exact hl A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
            B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1)
      have h₂ : L₂.card < 2 * (U \ S).card := by
        refine ih (U \ S).card (hU ▸ hRcard) (U \ S) hRnon L₂ ?_ ?_ rfl
        · intro T hT
          have hTP : T ∈ P := (Finset.mem_filter.mp hT).1
          exact ⟨(hn T (Finset.mem_of_mem_erase hTP)).1, (Finset.mem_filter.mp hT).2⟩
        · intro A hA B hB
          exact hl A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
            B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1)
      have hcover : P ⊆ L₁ ∪ L₂ := by
        intro T hTP
        have hTL : T ∈ L := Finset.mem_of_mem_erase hTP
        have hTU : T ⊆ U := (hn T hTL).2
        rw [Finset.mem_union]
        rcases hl S hSL T hTL with hdisj | hST | hTS
        · right
          refine Finset.mem_filter.mpr ⟨hTP, ?_⟩
          intro x hxT
          exact Finset.mem_sdiff.mpr ⟨hTU hxT, Finset.disjoint_right.mp hdisj hxT⟩
        · left
          have heq : S = T := Finset.eq_of_subset_of_card_le hST (hSmax T hTP)
          exact Finset.mem_filter.mpr ⟨hTP, heq ▸ Finset.Subset.refl S⟩
        · left
          exact Finset.mem_filter.mpr ⟨hTP, hTS⟩
      have hPcard : P.card ≤ L₁.card + L₂.card :=
        le_trans (Finset.card_le_card hcover) (Finset.card_union_le L₁ L₂)
      have hLcard : L.card ≤ P.card + 1 := by
        by_cases hUL : U ∈ L
        · have h : P.card + 1 = L.card := Finset.card_erase_add_one hUL
          omega
        · have h : P = L := Finset.erase_eq_of_not_mem hUL
          rw [h]
          omega
      omega
    · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      have hLsub : L ⊆ {U} := by
        intro T hTL
        by_cases hTU : T = U
        · exact Finset.mem_singleton.mpr hTU
        · have hTP : T ∈ P := Finset.mem_erase.mpr ⟨hTU, hTL⟩
          rw [hPempty] at hTP
          exact False.elim (Finset.not_mem_empty T hTP)
      have hLle : L.card ≤ 1 := by
        simpa using Finset.card_le_card hLsub
      have hUpos : 0 < U.card := Finset.card_pos.mpr hu
      omega

#print axioms laminar_count

end FractionalCuts
