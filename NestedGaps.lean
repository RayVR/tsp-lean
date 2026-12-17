import MissingIncidence

/-!
Each nested missing incidence adds one cut gap.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem internal_objective_mono {x : V → V → ℝ}
    (hx : SubtourFeasible x) (H : Finset V) {S T : Finset V} (hST : S ⊆ T) :
    objective (internalAcross H S) x ≤ objective (internalAcross H T) x := by
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_right _ (hx.nonneg u v)
  by_cases huv : u ∈ S ∧ v ∈ S
  · simp [internalAcross, huv, hST huv.1, hST huv.2]
  · have hn : 0 ≤ internalAcross H T u v := by
      by_cases ht : u ∈ T ∧ v ∈ T
      · simpa [internalAcross, ht] using delta_nonneg H u v
      · simp [internalAcross, ht]
    simpa [internalAcross, huv] using hn

private theorem trim_ssubset {A H J K : Finset V}
    (hHJ : A ∩ H ⊆ A ∩ J) (hJK : A ∩ J ⊂ A ∩ K) :
    (A ∩ Hᶜ) ∩ J ⊂ (A ∩ Hᶜ) ∩ K := by
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    have hz' := mem_inter.mp hz
    have hzAH := mem_inter.mp hz'.1
    have hzAJ : z ∈ A ∩ J := mem_inter.mpr ⟨hzAH.1, hz'.2⟩
    have hzAK := hJK.subset hzAJ
    exact mem_inter.mpr ⟨hz'.1, (mem_inter.mp hzAK).2⟩
  · obtain ⟨z, hzAK, hzAJ⟩ := exists_of_ssubset hJK
    intro heq
    have hzH : z ∉ H := by
      intro hzH
      exact hzAJ (hHJ (mem_inter.mpr ⟨(mem_inter.mp hzAK).1, hzH⟩))
    have hzRight : z ∈ (A ∩ Hᶜ) ∩ K :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hzAK).1, mem_compl.mpr hzH⟩,
        (mem_inter.mp hzAK).2⟩
    have hzLeft : z ∈ (A ∩ Hᶜ) ∩ J := heq ▸ hzRight
    have hzLeft' := mem_inter.mp hzLeft
    exact hzAJ (mem_inter.mpr ⟨(mem_inter.mp hzLeft'.1).1, hzLeft'.2⟩)

/-- Each nested missing incidence adds two units to the cut bound. -/
theorem nested_missing {x : V → V → ℝ} (hx : SubtourFeasible x)
    (M : Finset (Finset V)) (A : Finset V) (hp : A ≠ univ) (ha : A.Nonempty)
    (hpart : ∀ H ∈ M, (A ∩ H).Nonempty ∧ (A ∩ Hᶜ).Nonempty)
    (hn : ∀ H ∈ M, ∀ K ∈ M, H ≠ K →
      (A ∩ H ⊂ A ∩ K ∨ A ∩ K ⊂ A ∩ H))
    (hm : ∀ H ∈ M, objective (internalAcross H A) x = 0) :
    2 * ((M.card : ℝ) + 1) ≤ cutWeight x A := by
  classical
  induction hcard : M.card using Nat.strong_induction_on generalizing M A with
  | h n ih =>
    by_cases hM : M.Nonempty
    · obtain ⟨H, hHM, hmin⟩ :=
        exists_min_image M (fun K => (A ∩ K).card) hM
      have hsmall (K : Finset V) (hK : K ∈ M.erase H) : A ∩ H ⊂ A ∩ K := by
        have hKM : K ∈ M := mem_of_mem_erase hK
        rcases hn H hHM K hKM (ne_of_mem_erase hK).symm with hHK | hKH
        · exact hHK
        · have hlt := card_lt_card hKH
          have hle := hmin K hKM
          omega
      let C := A ∩ Hᶜ
      have hpC : C ≠ univ := by
        intro heq
        apply hp
        apply eq_univ_of_forall
        intro z
        have hzC : z ∈ C := by rw [heq]; exact mem_univ z
        exact (mem_inter.mp hzC).1
      have haC : C.Nonempty := (hpart H hHM).2
      have hpartC : ∀ K ∈ M.erase H,
          (C ∩ K).Nonempty ∧ (C ∩ Kᶜ).Nonempty := by
        intro K hK
        have hKM : K ∈ M := mem_of_mem_erase hK
        have hHK := hsmall K hK
        constructor
        · obtain ⟨z, hzAK, hzAH⟩ := exists_of_ssubset hHK
          have hzAK' := mem_inter.mp hzAK
          have hzH : z ∉ H := fun hzH =>
            hzAH (mem_inter.mpr ⟨hzAK'.1, hzH⟩)
          exact ⟨z, mem_inter.mpr
            ⟨mem_inter.mpr ⟨hzAK'.1, mem_compl.mpr hzH⟩, hzAK'.2⟩⟩
        · obtain ⟨z, hz⟩ := (hpart K hKM).2
          have hz' := mem_inter.mp hz
          have hzH : z ∉ H := by
            intro hzH
            have hzHK := hHK.subset (mem_inter.mpr ⟨hz'.1, hzH⟩)
            exact (mem_compl.mp hz'.2) (mem_inter.mp hzHK).2
          exact ⟨z, mem_inter.mpr
            ⟨mem_inter.mpr ⟨hz'.1, mem_compl.mpr hzH⟩, hz'.2⟩⟩
      have hnC : ∀ J ∈ M.erase H, ∀ K ∈ M.erase H, J ≠ K →
          (C ∩ J ⊂ C ∩ K ∨ C ∩ K ⊂ C ∩ J) := by
        intro J hJ K hK hJK
        have hJM : J ∈ M := mem_of_mem_erase hJ
        have hKM : K ∈ M := mem_of_mem_erase hK
        have hHJ := (hsmall J hJ).subset
        have hHK := (hsmall K hK).subset
        rcases hn J hJM K hKM hJK with hsub | hsub
        · exact Or.inl (trim_ssubset hHJ hsub)
        · exact Or.inr (trim_ssubset hHK hsub)
      have hmC : ∀ K ∈ M.erase H,
          objective (internalAcross K C) x = 0 := by
        intro K hK
        have hle := internal_objective_mono hx K
          (S := C) (T := A) inter_subset_left
        have hnonneg := internal_objective_nonneg hx K C
        have hzero := hm K (mem_of_mem_erase hK)
        linarith
      have herase : (M.erase H).card < n := by
        rw [← hcard]
        exact card_erase_lt_of_mem hHM
      have hrec := ih (M.erase H).card herase (M.erase H) C
        hpC haC hpartC hnC hmC rfl
      have hHA := hpart H hHM
      have hproper : A ∩ H ≠ univ := by
        intro heq
        apply hp
        apply eq_univ_of_forall
        intro z
        have hz : z ∈ A ∩ H := by rw [heq]; exact mem_univ z
        exact (mem_inter.mp hz).1
      have hfirst := hx.subtour (A ∩ H) hHA.1 hproper
      have hsplit := two_mul_internal_objective hx.symm H A
      have hzero := hm H hHM
      have hcut : cutWeight x A = cutWeight x (A ∩ H) + cutWeight x C := by
        dsimp only [C]
        linarith
      have hcards : (M.erase H).card + 1 = M.card := card_erase_add_one hHM
      have hcardsReal : ((M.erase H).card : ℝ) + 1 = (M.card : ℝ) := by
        exact_mod_cast hcards
      have hnReal : (M.card : ℝ) = n := by
        exact_mod_cast hcard
      rw [hcut]
      linarith
    · have hEmpty : M = ∅ := not_nonempty_iff_eq_empty.mp hM
      subst M
      simp at hcard
      subst n
      simpa using hx.subtour A ha hp

#print axioms nested_missing

end

end FractionalCuts
