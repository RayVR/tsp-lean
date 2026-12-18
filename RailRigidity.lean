import RailVertices

/-!
# Approximate rigidity of matching mixtures

A small mixture with a three-eighths cap gives a cover by three or six matchings.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J]

/-- The probability bound gives one of two exact covers with at most six matchings. -/
theorem matching_rigidity
    (R : Equiv.Perm (I × Bool)) (D : J → Finset I)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    (hmatch : ∀ j, Matching R (D j)) (hcard : Fintype.card J ≤ 6)
    (hcap : ∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) ≤ (3 : ℝ) / 8) :
    (∃ B : Fin 3 → Finset I, (∀ j, Matching R (B j)) ∧
      ∀ i, (univ.filter fun j ↦ i ∈ B j).card = 1) ∨
    (Fintype.card J = 6 ∧
      ∀ i, (univ.filter fun j ↦ i ∈ D j).card = 2) := by
  classical
  let N : I → Finset J := fun i ↦ univ.filter fun j ↦ i ∈ D j
  let μ : I → ℝ := fun i ↦ ∑ j, w j * if i ∈ D j then 1 else 0
  have hμN (i : I) : μ i = ∑ j ∈ N i, w j := by
    simp only [μ, N, sum_filter, mem_univ, if_true]
    apply sum_congr rfl
    intro j _
    by_cases h : i ∈ D j <;> simp [h]
  have hμcap (i : I) : μ i ≤ (3 : ℝ) / 8 := hcap i
  have hlocal (p : I × Bool) :
      μ p.1 + μ (R p).1 + μ (R (R p)).1 = 1 := by
    unfold μ
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      (∑ j, ((w j * (if p.1 ∈ D j then 1 else 0) +
          w j * (if (R p).1 ∈ D j then 1 else 0)) +
            w j * (if (R (R p)).1 ∈ D j then 1 else 0))) =
          ∑ j, w j * (Hits R (D j) p : ℝ) := by
        apply sum_congr rfl
        intro j _
        unfold Hits
        push_cast
        ring
      _ = ∑ j, w j := by
        apply sum_congr rfl
        intro j _
        rw [hmatch j p]
        simp
      _ = 1 := hwsum
  have hμlower (i : I) : (1 : ℝ) / 4 ≤ μ i := by
    have h := hlocal (i, false)
    have h₁ := hμcap (R (i, false)).1
    have h₂ := hμcap (R (R (i, false))).1
    linarith
  have hNpos (i : I) : (N i).Nonempty := by
    by_cases h : (N i).Nonempty
    · exact h
    · exfalso
      have he : N i = ∅ := not_nonempty_iff_eq_empty.mp h
      have hlo := hμlower i
      rw [hμN i, he, sum_empty] at hlo
      norm_num at hlo
  by_cases hone : ∃ i, (N i).card = 1
  · obtain ⟨i₀, hi₀⟩ := hone
    obtain ⟨j₀, hj₀⟩ := card_eq_one.mp hi₀
    have hj₀N : j₀ ∈ N i₀ := by rw [hj₀]; simp
    have hμj₀ : μ i₀ = w j₀ := by rw [hμN, hj₀]; simp
    have hj₀lo : (1 : ℝ) / 4 ≤ w j₀ := by rw [← hμj₀]; exact hμlower i₀
    have hj₀hi : w j₀ ≤ (3 : ℝ) / 8 := by rw [← hμj₀]; exact hμcap i₀
    have hdis : ∃ j, Disjoint (D j₀) (D j) := by
      by_cases hex : ∃ j, Disjoint (D j₀) (D j)
      · exact hex
      · exfalso
        have hn' (j : J) : ¬Disjoint (D j₀) (D j) := fun h ↦ hex ⟨j, h⟩
        have hother (j : J) (hne : j ≠ j₀) : w j ≤ (3 : ℝ) / 8 - w j₀ := by
          obtain ⟨i, hi, hij⟩ := not_disjoint_iff.mp (hn' j)
          have hsub : ({j₀, j} : Finset J) ⊆ N i := by
            intro q hq
            simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, hi⟩
            · exact mem_filter.mpr ⟨mem_univ _, hij⟩
          have hp : w j₀ + w j ≤ μ i := by
            calc
              w j₀ + w j = ∑ q ∈ ({j₀, j} : Finset J), w q := by
                simp [hne, Ne.symm hne, add_comm]
              _ ≤ ∑ q ∈ N i, w q :=
                sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ hw q)
              _ = μ i := (hμN i).symm
          linarith [hμcap i]
        have hrest := sum_le_sum (s := univ.erase j₀) fun j hj ↦
          hother j (ne_of_mem_erase hj)
        simp only [sum_const, nsmul_eq_mul] at hrest
        have hj₀mem : j₀ ∈ (univ : Finset J) := mem_univ _
        have hsize : ((univ.erase j₀).card : ℝ) ≤ 5 := by
          rw [card_erase_of_mem hj₀mem, card_univ]
          exact_mod_cast (show Fintype.card J - 1 ≤ 5 by omega)
        have hcoeff : 0 ≤ (3 : ℝ) / 8 - w j₀ := by linarith
        have hprod := mul_le_mul_of_nonneg_right hsize hcoeff
        have hsplit := sum_erase_add univ (fun j ↦ w j) hj₀mem
        rw [hwsum] at hsplit
        linarith
    obtain ⟨j₁, hd⟩ := hdis
    let C := (D j₀ ∪ D j₁)ᶜ
    have hC : Matching R C := by
      intro p
      have h₀ := hmatch j₀ p
      have h₁ := hmatch j₁ p
      have hd' := disjoint_left.mp hd
      have hind (i : I) :
          (if i ∈ C then 1 else 0) + (if i ∈ D j₀ then 1 else 0) +
            (if i ∈ D j₁ then 1 else 0) = (1 : ℕ) := by
        by_cases h₀ : i ∈ D j₀ <;> by_cases h₁ : i ∈ D j₁
        · exact (hd' h₀ h₁).elim
        · simp [C, h₀, h₁]
        · simp [C, h₀, h₁]
        · simp [C, h₀, h₁]
      have ha := hind p.1
      have hb := hind (R p).1
      have hc := hind (R (R p)).1
      unfold Hits at h₀ h₁ ⊢
      omega
    let B : Fin 3 → Finset I := ![D j₀, D j₁, C]
    left
    refine ⟨B, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hmatch j₀
      · exact hmatch j₁
      · exact hC
    · intro i
      have hd' := disjoint_left.mp hd
      by_cases h₀ : i ∈ D j₀
      · by_cases h₁ : i ∈ D j₁
        · exact (hd' h₀ h₁).elim
        · have he : (univ.filter fun j ↦ i ∈ B j) = {0} := by
            ext j
            fin_cases j <;> simp [B, C, h₀, h₁]
          simp [he]
      · by_cases h₁ : i ∈ D j₁
        · have he : (univ.filter fun j ↦ i ∈ B j) = {1} := by
            ext j
            fin_cases j <;> simp [B, C, h₀, h₁]
          simp [he]
        · have he : (univ.filter fun j ↦ i ∈ B j) = {2} := by
            ext j
            fin_cases j <;> simp [B, C, h₀, h₁]
          simp [he]
  · right
    have hcount (p : I × Bool) :
        (N p.1).card + (N (R p).1).card + (N (R (R p)).1).card =
          Fintype.card J := by
      unfold N
      rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
      calc
        (∑ j, (((if p.1 ∈ D j then 1 else 0) + if (R p).1 ∈ D j then 1 else 0) +
          if (R (R p)).1 ∈ D j then 1 else 0)) = ∑ j, 1 := by
            apply sum_congr rfl
            intro j _
            simpa [Hits] using hmatch j p
        _ = Fintype.card J := by simp
    have htwo (i : I) : 2 ≤ (N i).card := by
      have hp := (hNpos i).card_pos
      have hn : (N i).card ≠ 1 := fun h ↦ hone ⟨i, h⟩
      omega
    let i₀ : I := Classical.choice inferInstance
    have hJlo : 6 ≤ Fintype.card J := by
      have h := hcount (i₀, false)
      simp only [Prod.fst] at h
      have h₀ := htwo i₀
      have h₁ := htwo (R (i₀, false)).1
      have h₂ := htwo (R (R (i₀, false))).1
      omega
    have hJ : Fintype.card J = 6 := by omega
    refine ⟨hJ, fun i ↦ ?_⟩
    have h := hcount (i, false)
    simp only [Prod.fst] at h
    have h₀ := htwo i
    have h₁ := htwo (R (i, false)).1
    have h₂ := htwo (R (R (i, false))).1
    change (N i).card = 2
    omega

#print axioms RailBridge.Subdivision.matching_rigidity

/-- The six matchings cover each rail two times. -/
theorem six_matching_cover
    (R : Equiv.Perm (I × Bool)) (D : J → Finset I)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    (hmatch : ∀ j, Matching R (D j)) (hcard : Fintype.card J ≤ 6)
    (hcap : ∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) ≤ (3 : ℝ) / 8) :
    ∃ B : Fin 6 → Finset I, (∀ j, Matching R (B j)) ∧
      ∀ i, (univ.filter fun j ↦ i ∈ B j).card = 2 := by
  classical
  rcases matching_rigidity R D w hw hwsum hmatch hcard hcap with h | h
  · obtain ⟨A, hA, hcover⟩ := h
    let B : Fin 6 → Finset I := ![A 0, A 0, A 1, A 1, A 2, A 2]
    refine ⟨B, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [B, hA]
    · intro i
      obtain ⟨q, hq⟩ := card_eq_one.mp (hcover i)
      have hmem (j : Fin 3) : i ∈ A j ↔ j = q := by
        have he := Finset.ext_iff.mp hq j
        simpa using he
      fin_cases q
      · have he : (univ.filter fun j ↦ i ∈ B j) = {0, 1} := by
          ext j
          fin_cases j <;> simp [B, hmem]
        simp [he]
      · have he : (univ.filter fun j ↦ i ∈ B j) = {2, 3} := by
          ext j
          fin_cases j <;> simp [B, hmem]
        simp [he]
      · have he : (univ.filter fun j ↦ i ∈ B j) = {4, 5} := by
          ext j
          fin_cases j <;> simp [B, hmem]
        simp [he]
  · obtain ⟨hJ, hcover⟩ := h
    let e : Fin 6 ≃ J := Fintype.equivOfCardEq (by simpa using hJ.symm)
    let B : Fin 6 → Finset I := fun j ↦ D (e j)
    refine ⟨B, fun j ↦ hmatch (e j), fun i ↦ ?_⟩
    have himage : (univ.filter fun j : Fin 6 ↦ i ∈ B j).image e =
        univ.filter fun j : J ↦ i ∈ D j := by
      ext j
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hj
        exact ⟨e.symm j, by simpa [B] using hj, e.apply_symm_apply j⟩
    have hc := congrArg Finset.card himage
    rw [card_image_of_injective _ e.injective] at hc
    exact hc.trans (hcover i)

#print axioms RailBridge.Subdivision.six_matching_cover

end

end RailBridge.Subdivision
