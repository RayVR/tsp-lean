import TreeMetric

/-!
# Levels of a laminar split family

Each split copy occupies one level between its strict and weak ancestor counts.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- These shores have a copy at level `t`. -/
def levelCuts (L : Multiset (Finset V)) (t : ℕ) : Finset (Finset V) :=
  L.toFinset.filter fun A ↦
    (L.filter fun S ↦ A ⊂ S).card ≤ t ∧
      t < (L.filter fun S ↦ A ⊆ S).card

omit [Fintype V] in
/-- Each level shore occurs in the split multiset. -/
theorem levelCuts_mem {L : Multiset (Finset V)} {t : ℕ} {A : Finset V}
    (hA : A ∈ levelCuts L t) : A ∈ L := by
  exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hA).1

omit [Fintype V] in
private theorem contain_eq_strict_add_count (L : Multiset (Finset V)) (A : Finset V) :
    (L.filter fun S ↦ A ⊆ S).card =
      (L.filter fun S ↦ A ⊂ S).card + L.count A := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons S L ih =>
      simp only [Multiset.filter_cons, Multiset.count_cons]
      by_cases hAS : A ⊆ S
      · by_cases hEq : A = S
        · subst S
          simp [ih, ssubset_irrefl]
          omega
        · have hss : A ⊂ S := _root_.ssubset_iff_subset_ne.mpr ⟨hAS, hEq⟩
          simp [hAS, hEq, hss, ih, Nat.add_assoc]
          omega
      · have hne : A ≠ S := fun h ↦ hAS (h ▸ Subset.rfl)
        have hnss : ¬A ⊂ S := fun h ↦ hAS h.subset
        simp [hAS, hne, hnss, ih]

omit [Fintype V] in
private theorem contain_le_strict {L : Multiset (Finset V)} {A B : Finset V}
    (hAB : A ⊂ B) :
    (L.filter fun S ↦ B ⊆ S).card ≤ (L.filter fun S ↦ A ⊂ S).card := by
  apply Multiset.card_le_card
  apply Multiset.le_filter.mpr
  refine ⟨Multiset.filter_le _ _, ?_⟩
  intro S hS
  have hBS := (Multiset.mem_filter.mp hS).2
  exact _root_.ssubset_iff_subset_ne.mpr ⟨hAB.subset.trans hBS, fun h ↦
    hAB.not_subset (h ▸ hBS)⟩

omit [Fintype V] in
/-- The level intervals contain one slot for each split copy. -/
theorem levelCuts_card_sum (L : Multiset (Finset V)) :
    (∑ t ∈ Finset.range L.card, (levelCuts L t).card) = L.card := by
  have hlevel (A : Finset V) (hA : A ∈ L.toFinset) :
      (∑ t ∈ Finset.range L.card,
          if (L.filter fun S ↦ A ⊂ S).card ≤ t ∧
              t < (L.filter fun S ↦ A ⊆ S).card then (1 : ℕ) else 0) =
        L.count A := by
    let lo := (L.filter fun S ↦ A ⊂ S).card
    let hi := (L.filter fun S ↦ A ⊆ S).card
    have hhi : hi ≤ L.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have hfilter : (Finset.range L.card).filter (fun t ↦ lo ≤ t ∧ t < hi) =
        Finset.Ico lo hi := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · exact fun h ↦ ⟨h.2.1, h.2.2⟩
      · exact fun h ↦ ⟨h.2.trans_le hhi, h⟩
    rw [Finset.sum_boole, hfilter, Nat.card_Ico]
    norm_num
    have heq := contain_eq_strict_add_count L A
    change hi = lo + L.count A at heq
    omega
  simp only [levelCuts, Finset.card_filter, ← Finset.sum_boole]
  rw [Finset.sum_comm]
  calc
    (∑ A ∈ L.toFinset, ∑ t ∈ Finset.range L.card,
        if (L.filter fun S ↦ A ⊂ S).card ≤ t ∧
            t < (L.filter fun S ↦ A ⊆ S).card then (1 : ℕ) else 0) =
        ∑ A ∈ L.toFinset, L.count A :=
      Finset.sum_congr rfl fun A hA ↦ hlevel A hA
    _ = L.card := Multiset.toFinset_sum_count_eq L

omit [Fintype V] in
private theorem root_length_filter {r i : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S) :
    lengthSum L r i = (L.filter fun S ↦ i ∈ S).card := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | @cons S L ih =>
      have hr := (hm S (Multiset.mem_cons_self S L)).2
      have hm' : ∀ T ∈ L, T.Nonempty ∧ r ∉ T := by
        intro T hT
        exact hm T (Multiset.mem_cons_of_mem hT)
      rw [lengthSum_cons, ih hm', Multiset.filter_cons]
      by_cases hi : i ∈ S
      · simp [across, hr, hi]
        omega
      · simp [across, hr, hi]

omit [Fintype V] in
private theorem pair_length_filter (L : Multiset (Finset V)) (i j : V) :
    lengthSum L i j =
      (L.filter fun S ↦ (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)).card := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | @cons S L ih =>
      rw [lengthSum_cons, ih, Multiset.filter_cons]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [across, hi, hj] <;> omega

omit [Fintype V] in
private theorem exists_lowest_containing {i : V} {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hne : (L.filter fun S ↦ i ∈ S) ≠ 0) :
    ∃ A ∈ L, i ∈ A ∧ ∀ S ∈ L, i ∈ S → A ⊆ S := by
  let F := L.toFinset.filter fun S ↦ i ∈ S
  have hF : F.Nonempty := by
    obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨S, by simpa [F] using hS⟩
  obtain ⟨A, hAF, hmax⟩ := Finset.exists_max_image F
    (fun S ↦ (L.filter fun T ↦ S ⊆ T).card) hF
  have hAL : A ∈ L := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hAF).1
  have hAi : i ∈ A := (Finset.mem_filter.mp hAF).2
  refine ⟨A, hAL, hAi, ?_⟩
  intro S hSL hSi
  have hSF : S ∈ F := by simp [F, hSL, hSi]
  rcases hl A hAL S hSL with hd | hAS | hSA
  · exact (Finset.disjoint_left.mp hd hAi hSi).elim
  · exact hAS
  · by_cases hEq : A = S
    · exact hEq ▸ Subset.rfl
    · have hss : S ⊂ A := _root_.ssubset_iff_subset_ne.mpr ⟨hSA, Ne.symm hEq⟩
      have hle := contain_le_strict (L := L) hss
      have heq := contain_eq_strict_add_count L S
      have hpos : 0 < L.count S := Multiset.count_pos.mpr hSL
      have hcontra := hmax S hSF
      omega

omit [Fintype V] in
/-- A root path meets level `t` if and only if its depth is more than `t`. -/
theorem levelCuts_depth {r i : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) (t : ℕ) :
    t < lengthSum L r i ↔ ∃ A ∈ levelCuts L t, i ∈ A := by
  classical
  rw [root_length_filter hm]
  constructor
  · intro ht
    have hne : (L.filter fun S ↦ i ∈ S) ≠ 0 := by
      intro heq
      rw [heq] at ht
      simp at ht
    obtain ⟨A₀, hA₀L, hA₀i, hA₀⟩ := exists_lowest_containing hl hne
    have hA₀eq : (L.filter fun S ↦ A₀ ⊆ S).card =
        (L.filter fun S ↦ i ∈ S).card := by
      congr 1
      apply Multiset.filter_congr
      intro S hSL
      exact ⟨fun h ↦ h hA₀i, fun h ↦ hA₀ S hSL h⟩
    let C := L.toFinset.filter fun A ↦
      i ∈ A ∧ t < (L.filter fun S ↦ A ⊆ S).card
    have hC : C.Nonempty := by
      refine ⟨A₀, ?_⟩
      simp [C, hA₀L, hA₀i, hA₀eq, ht]
    obtain ⟨A, hAC, hmin⟩ := Finset.exists_min_image C
      (fun A ↦ (L.filter fun S ↦ A ⊆ S).card) hC
    have hAL : A ∈ L := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hAC).1
    have hAi : i ∈ A := (Finset.mem_filter.mp hAC).2.1
    have hAt : t < (L.filter fun S ↦ A ⊆ S).card :=
      (Finset.mem_filter.mp hAC).2.2
    have hlo : (L.filter fun S ↦ A ⊂ S).card ≤ t := by
      by_contra hn
      have hstrict : (L.filter fun S ↦ A ⊂ S) ≠ 0 := by
        intro heq
        rw [heq] at hn
        simp at hn
      let G := L.toFinset.filter fun B ↦ A ⊂ B
      have hG : G.Nonempty := by
        obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hstrict
        exact ⟨B, by simpa [G] using hB⟩
      obtain ⟨B, hBG, hmax⟩ := Finset.exists_max_image G
        (fun B ↦ (L.filter fun S ↦ B ⊆ S).card) hG
      have hBL : B ∈ L := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hBG).1
      have hAB : A ⊂ B := (Finset.mem_filter.mp hBG).2
      have hbase : ∀ S ∈ L, A ⊂ S → B ⊆ S := by
        intro S hSL hAS
        have hSG : S ∈ G := by simp [G, hSL, hAS]
        rcases hl B hBL S hSL with hd | hBS | hSB
        · obtain ⟨a, ha⟩ := (hm A hAL).1
          exact (Finset.disjoint_left.mp hd (hAB.subset ha) (hAS.subset ha)).elim
        · exact hBS
        · by_cases hEq : B = S
          · exact hEq ▸ Subset.rfl
          · have hss : S ⊂ B :=
              _root_.ssubset_iff_subset_ne.mpr ⟨hSB, Ne.symm hEq⟩
            have hle := contain_le_strict (L := L) hss
            have heq := contain_eq_strict_add_count L S
            have hpos : 0 < L.count S := Multiset.count_pos.mpr hSL
            have hcontra := hmax S hSG
            omega
      have hBeq : (L.filter fun S ↦ B ⊆ S).card =
          (L.filter fun S ↦ A ⊂ S).card := by
        congr 1
        apply Multiset.filter_congr
        intro S hSL
        exact ⟨fun h ↦ _root_.ssubset_iff_subset_ne.mpr
          ⟨hAB.subset.trans h, fun heq ↦ hAB.not_subset (heq ▸ h)⟩,
          fun h ↦ hbase S hSL h⟩
      have hBi : i ∈ B := hAB.subset hAi
      have hBC : B ∈ C := by
        simp [C, hBL, hBi, hBeq]
        omega
      have hmin' := hmin B hBC
      have hcount := contain_eq_strict_add_count L A
      have hpos : 0 < L.count A := Multiset.count_pos.mpr hAL
      rw [hBeq] at hmin'
      omega
    refine ⟨A, ?_, hAi⟩
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hAL, hlo, hAt⟩
  · rintro ⟨A, hA, hAi⟩
    have hsub : (L.filter fun S ↦ A ⊆ S).card ≤
        (L.filter fun S ↦ i ∈ S).card := by
      apply Multiset.card_le_card
      apply Multiset.le_filter.mpr
      refine ⟨Multiset.filter_le _ _, ?_⟩
      intro S hS
      exact (Multiset.mem_filter.mp hS).2 hAi
    exact (Finset.mem_filter.mp hA).2.2.trans_le hsub

omit [Fintype V] in
/-- Two different shores at one level are disjoint. -/
theorem levelCuts_pairwise_disjoint {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) (t : ℕ) :
    ∀ A ∈ levelCuts L t, ∀ B ∈ levelCuts L t, A ≠ B → Disjoint A B := by
  intro A hA B hB hne
  have hAm := levelCuts_mem hA
  have hBm := levelCuts_mem hB
  have hAI := (Finset.mem_filter.mp hA).2
  have hBI := (Finset.mem_filter.mp hB).2
  rcases hl A hAm B hBm with hd | hAB | hBA
  · exact hd
  · have hss : A ⊂ B := _root_.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩
    have hle := contain_le_strict (L := L) hss
    omega
  · have hss : B ⊂ A := _root_.ssubset_iff_subset_ne.mpr ⟨hBA, Ne.symm hne⟩
    have hle := contain_le_strict (L := L) hss
    omega

omit [Fintype V] in
private theorem membership_count_identity (L : Multiset (Finset V)) (i j : V) :
    (L.filter fun S ↦ i ∈ S).card + (L.filter fun S ↦ j ∈ S).card =
      (L.filter fun S ↦ (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)).card +
        2 * (L.filter fun S ↦ i ∈ S ∧ j ∈ S).card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons S L ih =>
      simp only [Multiset.filter_cons]
      by_cases hSi : i ∈ S <;> by_cases hSj : j ∈ S <;>
        simp [hSi, hSj] <;> omega

omit [Fintype V] in
/-- The level bounds the length of the initial segment that two root paths share. -/
theorem levelCuts_distance {r i j : V} {L : Multiset (Finset V)}
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A : Finset V} {t : ℕ} (hA : A ∈ levelCuts L t) (hi : i ∈ A) (hj : j ∉ A) :
    lengthSum L r i + lengthSum L r j ≤ lengthSum L i j + 2 * t := by
  let both := (L.filter fun S ↦ i ∈ S ∧ j ∈ S).card
  have hboth : both ≤ (L.filter fun S ↦ A ⊂ S).card := by
    apply Multiset.card_le_card
    apply Multiset.le_filter.mpr
    refine ⟨Multiset.filter_le _ _, ?_⟩
    intro S hS
    obtain ⟨hSL, hSi, hSj⟩ := by
      simpa only [Multiset.mem_filter, and_assoc] using hS
    rcases hl A (levelCuts_mem hA) S hSL with hd | hAS | hSA
    · exact (Finset.disjoint_left.mp hd hi hSi).elim
    · exact _root_.ssubset_iff_subset_ne.mpr ⟨hAS, fun heq ↦ hj (heq ▸ hSj)⟩
    · exact (hj (hSA hSj)).elim
  have hbt : both ≤ t := hboth.trans (Finset.mem_filter.mp hA).2.1
  rw [root_length_filter hm, root_length_filter hm, pair_length_filter]
  change (L.filter fun S ↦ i ∈ S).card + (L.filter fun S ↦ j ∈ S).card ≤
    (L.filter fun S ↦ (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)).card + 2 * t
  have hcount := membership_count_identity L i j
  change _ = _ + 2 * both at hcount
  omega

#print axioms levelCuts_mem
#print axioms levelCuts_card_sum
#print axioms levelCuts_depth
#print axioms levelCuts_pairwise_disjoint
#print axioms levelCuts_distance

end

end HalfCuts
