import TripleCenters
import TripleCovers
import Mathlib.Combinatorics.Hall.Basic

/-!
# Distinct choices in a cubic triple family

The removal of a perfect matching gives a two-regular bipartite graph.
This graph has two disjoint perfect matchings.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A two-regular bipartite graph is the disjoint union of two perfect choices. -/
theorem two_regular_choices (A : I → Finset V)
    (hrow : ∀ i, (A i).card = 2)
    (hcol : ∀ v, (univ.filter fun i ↦ v ∈ A i).card = 2) :
    ∃ f g : I ≃ V, (∀ i, f i ∈ A i) ∧ (∀ i, g i ∈ A i) ∧
      ∀ i, f i ≠ g i := by
  classical
  have hcard : Fintype.card I = Fintype.card V := by
    have hr : (∑ i, (A i).card) = 2 * Fintype.card I := by simp [hrow, mul_comm]
    have hc : (∑ v, (univ.filter fun i ↦ v ∈ A i).card) =
        2 * Fintype.card V := by simp [hcol, mul_comm]
    have heq : (∑ i, (A i).card) =
        ∑ v, (univ.filter fun i ↦ v ∈ A i).card := by
      calc
        _ = ∑ i, ∑ v, if v ∈ A i then 1 else 0 := by simp
        _ = ∑ v, ∑ i, if v ∈ A i then 1 else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro v _
          rw [card_filter]
    omega
  let e : I ≃ V := Fintype.equivOfCardEq hcard
  let a (i j : I) : ℕ := if e j ∈ A i then 1 else 0
  have harow (i : I) : ∑ j, a i j = 2 := by
    change (∑ j, if e j ∈ A i then 1 else 0) = 2
    calc
      _ = ∑ v, if v ∈ A i then 1 else 0 := e.sum_comp _
      _ = (A i).card := by simp
      _ = 2 := hrow i
  have hacol (j : I) : ∑ i, a i j = 2 := by
    change (∑ i, if e j ∈ A i then 1 else 0) = 2
    rw [← card_filter]
    exact hcol (e j)
  obtain ⟨p, hp⟩ := permutation_layers 2 a harow hacol
  let f : I ≃ V := (p 0).trans e
  let g : I ≃ V := (p 1).trans e
  have hpos (s : Fin 2) (i : I) : a i (p s i) = 1 := by
    have hle := single_le_sum (s := univ)
      (f := fun t : Fin 2 ↦ if p t i = p s i then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ s)
    have hone : 1 ≤ ∑ t : Fin 2, if p t i = p s i then 1 else 0 := by simpa using hle
    rw [hp] at hone
    have hale : a i (p s i) ≤ 1 := by unfold a; split <;> simp
    omega
  have hmem (s : Fin 2) (i : I) : e (p s i) ∈ A i := by
    have ht := hpos s i
    unfold a at ht
    split at ht <;> simp_all
  refine ⟨f, g, fun i ↦ hmem 0 i, fun i ↦ hmem 1 i, fun i ↦ ?_⟩
  change e (p 0 i) ≠ e (p 1 i)
  intro heq
  have hpEq : p 0 i = p 1 i := e.injective heq
  have hsum := hp i (p 0 i)
  have hale : a i (p 0 i) ≤ 1 := by unfold a; split <;> simp
  have hpEq' : p 1 i = p 0 i := hpEq.symm
  simp only [Fin.sum_univ_two, hpEq', if_true] at hsum
  omega

#print axioms two_regular_choices

/-- A perfect choice in a cubic triple family has two complementary perfect choices. -/
theorem complementary_choices (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (univ.filter fun i ↦ v ∈ T i).card = 3)
    (h : I ≃ V) (hh : ∀ i, h i ∈ T i) :
    ∃ f g : I ≃ V, (∀ i, f i ∈ T i) ∧ (∀ i, g i ∈ T i) ∧
      ∀ i, h i ≠ f i ∧ h i ≠ g i ∧ f i ≠ g i := by
  let A (i : I) := (T i).erase (h i)
  have hr (i) : (A i).card = 2 := by simp [A,card_erase_of_mem (hh i),hthree]
  have hc (v) : (univ.filter fun i => v ∈ A i).card = 2 := by
    have he : (univ.filter fun i => v ∈ A i) =
        (univ.filter fun i => v ∈ T i).erase (h.symm v) := by
      ext i
      simp [A,Equiv.eq_symm_apply,ne_comm]
    have hm : h.symm v ∈ (univ.filter fun i => v ∈ T i) := by
      simpa using hh (h.symm v)
    rw [he,card_erase_of_mem hm,hdegree]
  obtain ⟨f,g,hf,hg,hfg⟩ := two_regular_choices A hr hc
  exact ⟨f,g,fun i => (mem_erase.mp (hf i)).2,fun i => (mem_erase.mp (hg i)).2,
    fun i => ⟨(mem_erase.mp (hf i)).1.symm,(mem_erase.mp (hg i)).1.symm,hfg i⟩⟩

#print axioms complementary_choices

/-- Two perfect matchings can agree only at a specified incidence. -/
theorem double_choice (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (univ.filter fun i ↦ v ∈ T i).card = 3)
    (hsparse : ∀ U : Finset V, 2 ≤ U.card → U ≠ univ →
      (univ.filter fun i ↦ T i ⊆ U).card ≤ U.card - 2)
    (i : I) (v : V) (hv : v ∈ T i) :
    ∃ h g : I ≃ V, (∀ j, h j ∈ T j) ∧ (∀ j, g j ∈ T j) ∧
      h i = v ∧ g i = v ∧ ∀ j, j ≠ i → h j ≠ g j := by
  classical
  let R : Finset I := univ.filter fun j ↦ v ∉ T j
  let C : Finset V := univ \ T i
  let nbr (j : ↑R) : Finset ↑C := univ.filter fun w ↦ w.1 ∈ T j.1
  have hcardIV : Fintype.card I = Fintype.card V := by
    have hr : (∑ j, (T j).card) = 3 * Fintype.card I := by simp [hthree, mul_comm]
    have hc : (∑ w, (univ.filter fun j ↦ w ∈ T j).card) =
        3 * Fintype.card V := by simp [hdegree, mul_comm]
    have heq : (∑ j, (T j).card) =
        ∑ w, (univ.filter fun j ↦ w ∈ T j).card := by
      calc
        _ = ∑ j, ∑ w, if w ∈ T j then 1 else 0 := by simp
        _ = ∑ w, ∑ j, if w ∈ T j then 1 else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro w _
          rw [card_filter]
    omega
  have hcardR : R.card = Fintype.card I - 3 := by
    have hp := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset I)) (p := fun j ↦ v ∈ T j)
    change (univ.filter fun j ↦ v ∈ T j).card + R.card = Fintype.card I at hp
    rw [hdegree] at hp
    omega
  have hcardC : C.card = Fintype.card V - 3 := by
    dsimp only [C]
    rw [card_sdiff (subset_univ _), card_univ, hthree]
  have hcardRC : Fintype.card ↑R = Fintype.card ↑C := by
    rw [Fintype.card_coe, Fintype.card_coe, hcardR, hcardC, hcardIV]
  have hall (A : Finset ↑R) : A.card ≤ (A.biUnion nbr).card := by
    by_cases hA : A = ∅
    · simp [hA]
    let U : Finset V := A.biUnion fun j ↦ T j.1
    have hUthree : 3 ≤ U.card := by
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hA
      have hsub : T j.1 ⊆ U := subset_biUnion_of_mem (fun j : ↑R ↦ T j.1) hj
      rw [← hthree j.1]
      exact card_le_card hsub
    have hvU : v ∉ U := by
      intro h
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp h
      exact (mem_filter.mp j.2).2 hvj
    have hUne : U ≠ univ := by
      intro h
      exact hvU (h.symm ▸ mem_univ v)
    have hAsub : A.card ≤ (univ.filter fun j ↦ T j ⊆ U).card := by
      let A₀ : Finset I := A.image fun j ↦ j.1
      have hcardA₀ : A₀.card = A.card := card_image_of_injective A Subtype.val_injective
      rw [← hcardA₀]
      apply card_le_card
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _, subset_biUnion_of_mem (fun y : ↑R ↦ T y.1) hx⟩
    have hs := hsparse U (by omega) hUne
    have hAU : A.card + 2 ≤ U.card := by omega
    let Q := U \ T i
    have hQcard : A.card ≤ Q.card := by
      have hinter : (U ∩ T i).card ≤ 2 := by
        have hsub : U ∩ T i ⊆ (T i).erase v := by
          intro w hw
          obtain ⟨hwU, hwT⟩ := mem_inter.mp hw
          exact mem_erase.mpr ⟨fun e ↦ hvU (e ▸ hwU), hwT⟩
        have hcardErase : ((T i).erase v).card = 2 := by
          rw [card_erase_of_mem hv, hthree]
        rw [← hcardErase]
        exact card_le_card hsub
      have hremove : U.card ≤ Q.card + 2 := by
        calc
          U.card ≤ (U \ T i).card + (U ∩ T i).card := by
            rw [card_sdiff_add_card_inter]
          _ ≤ Q.card + 2 := Nat.add_le_add_left hinter _
      omega
    have hQunion : Q.card ≤ (A.biUnion nbr).card := by
      let f : ↑Q → {w : ↑C // w ∈ A.biUnion nbr} := fun w ↦ by
        have hwU : w.1 ∈ U := (mem_sdiff.mp w.2).1
        have hwT : w.1 ∉ T i := (mem_sdiff.mp w.2).2
        have hwC : w.1 ∈ C := by exact mem_sdiff.mpr ⟨mem_univ _, hwT⟩
        refine ⟨⟨w.1, hwC⟩, ?_⟩
        obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hwU
        exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hwj⟩⟩
      have hf : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        exact congrArg (fun z ↦ z.1.1) hab
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    exact hQcard.trans hQunion
  obtain ⟨c, hcInj, hcMem⟩ := (all_card_le_biUnion_card_iff_exists_injective nbr).mp hall
  let eRC : ↑R ≃ ↑C := Equiv.ofBijective c
    ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hcInj, hcardRC⟩)
  have heRCmem (j : ↑R) : (eRC j).1 ∈ T j.1 := by
    have h := hcMem j
    change c j ∈ nbr j at h
    exact (mem_filter.mp h).2
  let I₀ := {j : I // j ≠ i}
  let V₀ := {w : V // w ≠ v}
  let chosen (j : I₀) (w : V₀) : Prop :=
    ∃ z : ↑R, z.1 = j.1 ∧ (eRC z).1 = w.1
  let B (j : I₀) : Finset V₀ := univ.filter fun w ↦ w.1 ∈ T j.1
  let A₀ (j : I₀) : Finset V₀ := (B j).filter fun w ↦ ¬chosen j w
  have hBcard (j : I₀) : (B j).card = (T j.1).card - if v ∈ T j.1 then 1 else 0 := by
    have himage : (B j).image Subtype.val = (T j.1).erase v := by
      ext w
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, (mem_filter.mp hz).2⟩
      · rintro ⟨hwv, hwT⟩
        exact ⟨⟨w, hwv⟩, mem_filter.mpr ⟨mem_univ _, hwT⟩, rfl⟩
    rw [← card_image_of_injective (B j) Subtype.val_injective, himage]
    by_cases h : v ∈ T j.1
    · simp [h, card_erase_of_mem]
    · simp [h, erase_eq_of_not_mem]
  have hrow₀ (j : I₀) : (A₀ j).card = 2 := by
    by_cases hjR : j.1 ∈ R
    · let z : ↑R := ⟨j.1, hjR⟩
      have hzv : (eRC z).1 ≠ v := by
        intro e
        have hnot : (eRC z).1 ∉ T i := (mem_sdiff.mp (eRC z).2).2
        exact hnot (e.symm ▸ hv)
      let w : V₀ := ⟨(eRC z).1, hzv⟩
      have hwB : w ∈ B j := mem_filter.mpr ⟨mem_univ _, heRCmem z⟩
      have hchosen (y : V₀) : chosen j y ↔ y = w := by
        constructor
        · rintro ⟨z', hz'j, hz'y⟩
          have hzz : z' = z := Subtype.ext hz'j
          subst z'
          exact Subtype.ext hz'y.symm
        · rintro rfl
          exact ⟨z, rfl, rfl⟩
      have hAeq : A₀ j = (B j).erase w := by
        ext y
        simp only [A₀, mem_filter, hchosen, mem_erase]
        tauto
      have hjv : v ∉ T j.1 := (mem_filter.mp hjR).2
      rw [hAeq, card_erase_of_mem hwB, hBcard, hthree]
      simp [hjv]
    · have hjv : v ∈ T j.1 := by
        by_contra h
        exact hjR (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hnone (w : V₀) : ¬chosen j w := by
        rintro ⟨z, hz, _⟩
        have hzR : j.1 ∈ R := by simpa [hz] using z.2
        exact hjR hzR
      have hAeq : A₀ j = B j := by ext w; simp [A₀, hnone]
      rw [hAeq, hBcard, hthree]
      simp [hjv]
  have hcol₀ (w : V₀) : (univ.filter fun j ↦ w ∈ A₀ j).card = 2 := by
    let D : Finset I₀ := univ.filter fun j ↦ w.1 ∈ T j.1
    have hDcard : D.card = 3 - if w.1 ∈ T i then 1 else 0 := by
      have himage : D.image Subtype.val = (univ.filter fun j ↦ w.1 ∈ T j).erase i := by
        ext j
        simp only [mem_image, mem_erase, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.2, (mem_filter.mp hz).2⟩
        · rintro ⟨hji, hwj⟩
          exact ⟨⟨j, hji⟩, mem_filter.mpr ⟨mem_univ _, hwj⟩, rfl⟩
      rw [← card_image_of_injective D Subtype.val_injective, himage]
      by_cases h : w.1 ∈ T i
      · calc
          ((univ.filter fun j ↦ w.1 ∈ T j).erase i).card =
              (univ.filter fun j ↦ w.1 ∈ T j).card - 1 :=
            card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
          _ = 3 - 1 := by rw [hdegree]
          _ = 3 - if w.1 ∈ T i then 1 else 0 := by simp [h]
      · calc
          ((univ.filter fun j ↦ w.1 ∈ T j).erase i).card =
              (univ.filter fun j ↦ w.1 ∈ T j).card :=
            congrArg card (erase_eq_of_not_mem (by simpa using h))
          _ = 3 := hdegree w.1
          _ = 3 - if w.1 ∈ T i then 1 else 0 := by simp [h]
    by_cases hwTi : w.1 ∈ T i
    · have hnone (j : I₀) : ¬chosen j w := by
        rintro ⟨z, _, hzw⟩
        have hzC : (eRC z).1 ∉ T i := (mem_sdiff.mp (eRC z).2).2
        exact hzC (hzw ▸ hwTi)
      have heq : (univ.filter fun j ↦ w ∈ A₀ j) = D := by
        ext j
        simp [A₀, B, D, hnone]
      rw [heq, hDcard]
      simp [hwTi]
    · have hwC : w.1 ∈ C := mem_sdiff.mpr ⟨mem_univ _, hwTi⟩
      let z : ↑R := eRC.symm ⟨w.1, hwC⟩
      have hzi : z.1 ≠ i := by
        intro e
        have hzv : v ∉ T z.1 := (mem_filter.mp z.2).2
        exact hzv (e ▸ hv)
      let j₀ : I₀ := ⟨z.1, hzi⟩
      have hjD : j₀ ∈ D := mem_filter.mpr ⟨mem_univ _, by
        have := heRCmem z
        simpa [z] using this⟩
      have hchosen (j : I₀) : chosen j w ↔ j = j₀ := by
        constructor
        · rintro ⟨z', hz'j, hz'w⟩
          have he : eRC z' = eRC z := Subtype.ext (by simpa [z] using hz'w)
          have hzz : z' = z := eRC.injective he
          exact Subtype.ext (hz'j.symm.trans (congrArg Subtype.val hzz))
        · rintro rfl
          exact ⟨z, rfl, by simp [z]⟩
      have heq : (univ.filter fun j ↦ w ∈ A₀ j) = D.erase j₀ := by
        ext j
        simp only [A₀, B, mem_filter, mem_univ, true_and, D, mem_erase, hchosen]
        tauto
      rw [heq, card_erase_of_mem hjD, hDcard]
      simp [hwTi]
  obtain ⟨f₀, g₀, hf₀, hg₀, hfg₀⟩ := two_regular_choices A₀ hrow₀ hcol₀
  let extend (e : I₀ ≃ V₀) : I ≃ V := Equiv.ofBijective
    (fun j ↦ if hji : j = i then v else (e ⟨j, hji⟩).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b hab
      by_cases hai : a = i
      · subst a
        by_cases hbi : b = i
        · exact hbi.symm
        simp only [dif_pos rfl, dif_neg hbi] at hab
        exact (e ⟨b, hbi⟩).2 hab.symm |>.elim
      · by_cases hbi : b = i
        · subst b
          simp only [dif_neg hai, dif_pos rfl] at hab
          exact (e ⟨a, hai⟩).2 hab |>.elim
        · simp only [dif_neg hai, dif_neg hbi] at hab
          exact Subtype.ext_iff.mp (e.injective (Subtype.ext hab)), hcardIV⟩)
  let f := extend f₀
  let g := extend g₀
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simpa [f, extend] using hv
    have hm := hf₀ ⟨j, hji⟩
    simpa [f, extend, hji] using (mem_filter.mp (mem_filter.mp hm).1).2
  · intro j
    by_cases hji : j = i
    · subst j
      simpa [g, extend] using hv
    have hm := hg₀ ⟨j, hji⟩
    simpa [g, extend, hji] using (mem_filter.mp (mem_filter.mp hm).1).2
  · simp [f, extend]
  · simp [g, extend]
  · intro j hji heq
    apply hfg₀ ⟨j, hji⟩
    apply Subtype.ext
    simpa [f, g, extend, hji] using heq

#print axioms double_choice

end

end FractionalCuts
