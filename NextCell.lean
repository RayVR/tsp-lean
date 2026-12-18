import NodeBudget

/-!
# The cell beside a terminal side

An immediate terminal side leaves one zero-distance cell before the next
split. That cell has the terminal direction and at most one other direction.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem splitSides_compatible {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {C P : Finset V} (hC : C ∈ splitSides L) (hP : P ∈ splitSides L) :
    Disjoint C P ∨ C ⊆ P ∨ P ⊆ C ∨ Cᶜ ⊆ P := by
  rcases splitSide_mem_or_compl_mem hC with hCL | hCcL <;>
    rcases splitSide_mem_or_compl_mem hP with hPL | hPcL
  · rcases hl C hCL P hPL with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases hl C hCL Pᶜ hPcL with h | h | h
    · exact Or.inr (Or.inl fun i hiC ↦ by
        by_contra hiP
        exact disjoint_left.mp h hiC (by simpa using hiP))
    · exact Or.inl (disjoint_left.mpr fun i hiC hiP ↦
        (mem_compl.mp (h hiC)) hiP)
    · exact Or.inr (Or.inr (Or.inr fun i hiCc ↦ by
        by_contra hiP
        have hiPc : i ∈ Pᶜ := by simpa using hiP
        exact (mem_compl.mp hiCc) (h hiPc)))
  · rcases hl Cᶜ hCcL P hPL with h | h | h
    · exact Or.inr (Or.inr (Or.inl fun i hiP ↦ by
        by_contra hiC
        have hiCc : i ∈ Cᶜ := by simpa using hiC
        exact disjoint_left.mp h hiCc hiP))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (disjoint_left.mpr fun i hiC hiP ↦
        (mem_compl.mp (h hiP)) hiC)
  · rcases hl Cᶜ hCcL Pᶜ hPcL with h | h | h
    · exact Or.inr (Or.inr (Or.inr fun i hiCc ↦ by
        by_contra hiP
        have hiPc : i ∈ Pᶜ := by simpa using hiP
        exact disjoint_left.mp h hiCc hiPc))
    · exact Or.inr (Or.inr (Or.inl (Finset.compl_subset_compl.mp h)))
    · exact Or.inr (Or.inl (Finset.compl_subset_compl.mp h))

private theorem refinement_of_separation {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {C S : Finset V} (hC : C ∈ splitSides L) (hSL : S ∈ L)
    {i j : V} (hiC : i ∈ C) (hjC : j ∈ C) (hsep : across S i j = 1) :
    S ⊂ C ∨ Sᶜ ⊂ C := by
  have hSS : S ∈ splitSides L :=
    mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
  rcases splitSides_compatible hl hC hSS with hdisj | hCS | hSC | hCcS
  · unfold across at hsep
    have hiS : i ∉ S := fun hiS ↦ disjoint_left.mp hdisj hiC hiS
    have hjS : j ∉ S := fun hjS ↦ disjoint_left.mp hdisj hjC hjS
    simp [hiS, hjS] at hsep
  · by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
    · simp [across, hiS, hjS] at hsep
    · exact (hjS (hCS hjC)).elim
    · exact (hiS (hCS hiC)).elim
    · simp [across, hiS, hjS] at hsep
  · by_cases hEq : S = C
    · subst S
      simp [across, hiC, hjC] at hsep
    · exact Or.inl (_root_.ssubset_iff_subset_ne.mpr ⟨hSC, hEq⟩)
  · have hScC : Sᶜ ⊆ C := by
      simpa using (Finset.compl_subset_compl.mpr hCcS)
    by_cases hEq : Sᶜ = C
    · have hiSc : i ∈ Sᶜ := hEq.symm ▸ hiC
      have hjSc : j ∈ Sᶜ := hEq.symm ▸ hjC
      have hiS : i ∉ S := by simpa using hiSc
      have hjS : j ∉ S := by simpa using hjSc
      simp [across, hiS, hjS] at hsep
    · exact Or.inr (_root_.ssubset_iff_subset_ne.mpr ⟨hScC, hEq⟩)

/-- The difference after an immediate terminal side is one low-degree cell. -/
theorem next_cell {L : Multiset (Finset V)}
    (hL : 0 < L.card)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {T C : Finset V} (hT : T ∈ terminalSides L)
    (hC : C ∈ splitSides L) (hTC : T ⊂ C)
    (hmin : ∀ P ∈ splitSides L, P ⊂ C → P = T) :
    C \ T ∈ splitCells L ∧
      (cellDirs L (C \ T)).card ≤ 2 ∧ T ∈ cellDirs L (C \ T) := by
  have hTC' : T ⊂ C := by
    by_cases hzero : L.card = 0
    · omega
    · exact hTC
  let B := C \ T
  have hBne : B.Nonempty := by
    simpa [B] using Finset.sdiff_nonempty.mpr hTC'.not_subset
  have hzero {i j : V} (hi : i ∈ B) (hj : j ∈ B) :
      lengthSum L i j = 0 := by
    unfold lengthSum
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨S, hSL, rfl⟩ := Multiset.mem_map.mp hz
    by_cases hsep : across S i j = 1
    · have hi' : i ∈ C \ T := by simpa [B] using hi
      have hj' : j ∈ C \ T := by simpa [B] using hj
      have hiC : i ∈ C := (mem_sdiff.mp hi').1
      have hjC : j ∈ C := (mem_sdiff.mp hj').1
      rcases refinement_of_separation hl hC hSL hiC hjC hsep with hSC | hScC
      · have hEq := hmin S
          (mem_union_left _ (Multiset.mem_toFinset.mpr hSL)) hSC
        have hiT : i ∉ T := (mem_sdiff.mp hi').2
        have hjT : j ∉ T := (mem_sdiff.mp hj').2
        rw [hEq] at hsep
        simp [across, hiT, hjT] at hsep
      · have hScS : Sᶜ ∈ splitSides L := compl_mem_splitSides.mpr
          (mem_union_left _ (Multiset.mem_toFinset.mpr hSL))
        have hEq := hmin Sᶜ hScS hScC
        have hiT : i ∉ T := (mem_sdiff.mp hi').2
        have hjT : j ∉ T := (mem_sdiff.mp hj').2
        have hiSc : i ∉ Sᶜ := by simpa [hEq] using hiT
        have hjSc : j ∉ Sᶜ := by simpa [hEq] using hjT
        have hiS : i ∈ S := by simpa using hiSc
        have hjS : j ∈ S := by simpa using hjSc
        simp [across, hiS, hjS] at hsep
    · unfold across at hsep ⊢
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp_all
  obtain ⟨b, hbB⟩ := hBne
  have hbCell : splitCell L b ∈ splitCells L := by simp [splitCells]
  have hBsub : B ⊆ splitCell L b := by
    intro i hiB
    exact mem_splitCell.mpr (hzero hbB hiB)
  have hCellC : splitCell L b ⊆ C := by
    rcases splitSide_cell_uniform hbCell hC with h | h
    · exact h
    · have hb' : b ∈ C \ T := by simpa [B] using hbB
      exact (disjoint_left.mp h (self_mem_splitCell L b) (mem_sdiff.mp hb').1).elim
  have hCellT : Disjoint (splitCell L b) T := by
    have hTS : T ∈ splitSides L := (mem_terminalSides.mp hT).1
    rcases splitSide_cell_uniform hbCell hTS with h | h
    · have hb' : b ∈ C \ T := by simpa [B] using hbB
      have hbT : b ∉ T := (mem_sdiff.mp hb').2
      exact (hbT (h (self_mem_splitCell L b))).elim
    · exact h
  have hCellB : splitCell L b ⊆ B := by
    intro i hiCell
    simp only [B, mem_sdiff]
    exact ⟨hCellC hiCell, fun hiT ↦ disjoint_left.mp hCellT hiCell hiT⟩
  have hBeq : B = splitCell L b := Subset.antisymm hBsub hCellB
  have hBcell : B ∈ splitCells L := hBeq.symm ▸ hbCell
  have hTB : Disjoint T B := by
    exact disjoint_left.mpr fun i hiT hiB ↦ (mem_sdiff.mp hiB).2 hiT
  have hTdir : T ∈ cellDirs L B := by
    apply mem_cellDirs.mpr
    refine ⟨(mem_terminalSides.mp hT).1, hTB, ?_⟩
    intro P hPS hPB hTP
    rcases splitSides_compatible hl hC hPS with hCP | hCP | hPC | hCcP
    · obtain ⟨t, htT⟩ := (mem_terminalSides.mp hT).2.1
      exact (disjoint_left.mp hCP (hTC'.subset htT) (hTP htT)).elim
    · exact (disjoint_left.mp hPB (hCP (mem_sdiff.mp hbB).1) hbB).elim
    · by_cases hEq : P = C
      · exact (disjoint_left.mp hPB (hEq.symm ▸ (mem_sdiff.mp hbB).1) hbB).elim
      · have hPssC : P ⊂ C :=
          _root_.ssubset_iff_subset_ne.mpr ⟨hPC, hEq⟩
        exact (hmin P hPS hPssC) ▸ Subset.rfl
    · have hPcS : Pᶜ ∈ splitSides L := compl_mem_splitSides.mpr hPS
      have hPcC : Pᶜ ⊆ C := by
        simpa using (Finset.compl_subset_compl.mpr hCcP)
      have hPcNeC : Pᶜ ≠ C := by
        intro hEq
        obtain ⟨t, htT⟩ := (mem_terminalSides.mp hT).2.1
        have htP := hTP htT
        exact (mem_compl.mp (hEq.symm ▸ hTC'.subset htT)) htP
      have hPcSsC : Pᶜ ⊂ C :=
        _root_.ssubset_iff_subset_ne.mpr ⟨hPcC, hPcNeC⟩
      have hPcT : Pᶜ = T := hmin Pᶜ hPcS hPcSsC
      have hbPc : b ∈ Pᶜ := by
        exact mem_compl.mpr fun hbP ↦ disjoint_left.mp hPB hbP hbB
      exact ((mem_sdiff.mp hbB).2 (hPcT ▸ hbPc)).elim
  have hdirs : cellDirs L B ⊆ {T, Cᶜ} := by
    intro A hAD
    by_cases hAT : A = T
    · simp [hAT]
    have hdisjAT : Disjoint A T :=
      cellDirs_pairwise_disjoint hl hBcell hAD hTdir hAT
    have hAC : Disjoint A C := by
      apply disjoint_left.mpr
      intro i hiA hiC
      by_cases hiT : i ∈ T
      · exact disjoint_left.mp hdisjAT hiA hiT
      · have hiB : i ∈ B := by simp [B, hiC, hiT]
        exact disjoint_left.mp (mem_cellDirs.mp hAD).2.1 hiA hiB
    have hsub : A ⊆ Cᶜ := by
      intro i hiA
      exact mem_compl.mpr fun hiC ↦ disjoint_left.mp hAC hiA hiC
    have hCcs : Cᶜ ∈ splitSides L := compl_mem_splitSides.mpr hC
    have hCcB : Disjoint Cᶜ B := by
      exact disjoint_left.mpr fun i hiCc hiB ↦
        (mem_compl.mp hiCc) (mem_sdiff.mp hiB).1
    have hrev := (mem_cellDirs.mp hAD).2.2 Cᶜ hCcs hCcB hsub
    have hEq : A = Cᶜ := Subset.antisymm hsub hrev
    simp [hEq]
  have hcard : (cellDirs L B).card ≤ ({T, Cᶜ} : Finset (Finset V)).card :=
    card_le_card hdirs
  refine ⟨hBcell, ?_, hTdir⟩
  simpa using hcard.trans (card_insert_le T {Cᶜ})

#print axioms next_cell

end

end HalfCuts
