import BranchCells

/-!
# Branch excess and terminal sides

Terminal sides are the leaf cells of the split tree. This file counts branch
excess against those leaves.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- All terminal sides of one split tree. -/
def terminalSides (L : Multiset (Finset V)) : Finset (Finset V) :=
  by
    classical
    exact (splitSides L).filter fun A => terminalSide L A

@[simp]
theorem mem_terminalSides {L : Multiset (Finset V)} {A : Finset V} :
    A ∈ terminalSides L ↔ terminalSide L A := by
  simp [terminalSides, terminalSide]

theorem terminalSide_eq_splitCell {L : Multiset (Finset V)} {A : Finset V}
    (hA : terminalSide L A) : ∃ i, A = splitCell L i := by
  obtain ⟨i, hiA⟩ := hA.2.1
  have hAi : A ⊆ splitCell L i := fun j hjA =>
    mem_splitCell.mpr (hA.2.2 i hiA j hjA)
  have hcell : splitCell L i ∈ splitCells L := by simp [splitCells]
  rcases splitSide_cell_uniform hcell hA.1 with h | h
  · exact ⟨i, Subset.antisymm hAi h⟩
  · exact (disjoint_left.mp h (self_mem_splitCell L i) hiA).elim

theorem terminalSide_mem_splitCells {L : Multiset (Finset V)} {A : Finset V}
    (hA : terminalSide L A) : A ∈ splitCells L := by
  obtain ⟨i, rfl⟩ := terminalSide_eq_splitCell hA
  simp [splitCells]

theorem one_dir_terminal_cell {L : Multiset (Finset V)}
    {B : Finset V} (hB : B ∈ splitCells L)
    (hcard : (cellDirs L B).card = 1) : terminalSide L B := by
  obtain ⟨A, hEq⟩ := card_eq_one.mp hcard
  have hAD : A ∈ cellDirs L B := by simp [hEq]
  have hcover := cellDirs_cover hB
  rw [hEq] at hcover
  have hABc : A = Bᶜ := by simpa using hcover
  refine ⟨?_, splitCells_nonempty hB, ?_⟩
  · have hAS := (mem_cellDirs.mp hAD).1
    rw [hABc] at hAS
    exact compl_mem_splitSides.mp hAS
  · exact fun i hi j hj => splitCells_inside_zero hB hi hj

theorem terminalSides_two_le {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card) : 2 ≤ (terminalSides L).card := by
  obtain ⟨S, hSL⟩ := Multiset.card_pos_iff_exists_mem.mp hL
  have hSS : S ∈ splitSides L :=
    mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
  have hScS : Sᶜ ∈ splitSides L := compl_mem_splitSides.mpr hSS
  obtain ⟨A, hAt, hAS⟩ := exists_terminal_subset hm hl hSS
  obtain ⟨B, hBt, hBSc⟩ := exists_terminal_subset hm hl hScS
  have hAB : A ≠ B := by
    intro h
    obtain ⟨a, haA⟩ := hAt.2.1
    have haS := hAS haA
    have haSc := hBSc (h ▸ haA)
    exact (mem_compl.mp haSc) haS
  have hAm : A ∈ terminalSides L := mem_terminalSides.mpr hAt
  have hBm : B ∈ terminalSides L := mem_terminalSides.mpr hBt
  have hsub : ({A, B} : Finset (Finset V)) ⊆ terminalSides L := by
    intro T hT
    simp only [mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact hAm
    · exact hBm
  have hc := card_le_card hsub
  simpa [hAB] using hc

omit [Fintype V] [DecidableEq V] in
/-- The total positive branch excess. -/
def branchExcess (L : Multiset (Finset V)) : ℕ :=
  ∑ B ∈ splitCells L, ((cellDirs L B).card - 2)

/-- Directions that point away from the selected root cell. -/
def rootedDirs (L : Multiset (Finset V)) (R B : Finset V) : Finset (Finset V) :=
  (cellDirs L B).filter fun A => Disjoint A R

theorem rootedDirs_subset_dirs (L : Multiset (Finset V)) (R B : Finset V) :
    rootedDirs L R B ⊆ cellDirs L B := by
  exact filter_subset _ _

theorem root_rootedDirs {L : Multiset (Finset V)} {R : Finset V} :
    rootedDirs L R R = cellDirs L R := by
  apply Subset.antisymm (filter_subset _ _)
  intro A hA
  exact mem_filter.mpr ⟨hA, (mem_cellDirs.mp hA).2.1⟩

theorem nonroot_rootedDirs_card {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {R B : Finset V} (hR : R ∈ splitCells L) (hB : B ∈ splitCells L)
    (hne : B ≠ R) : (rootedDirs L R B).card + 1 = (cellDirs L B).card := by
  have hBR : Disjoint B R := splitCells_disjoint hB hR hne
  obtain ⟨r, hrR⟩ := splitCells_nonempty hR
  have hrB : r ∉ B := fun hrB => disjoint_left.mp hBR hrB hrR
  have hrBc : r ∈ Bᶜ := mem_compl.mpr hrB
  rw [← cellDirs_cover hB] at hrBc
  obtain ⟨P, hPD, hrP⟩ := mem_biUnion.mp hrBc
  have hRP : R ⊆ P := by
    rcases splitSide_cell_uniform hR (mem_cellDirs.mp hPD).1 with h | h
    · exact h
    · exact (disjoint_left.mp h hrR hrP).elim
  have hfilter : rootedDirs L R B = (cellDirs L B).erase P := by
    ext A
    simp only [rootedDirs, mem_filter, mem_erase]
    constructor
    · rintro ⟨hAD, hAR⟩
      exact ⟨fun h => by
        subst A
        obtain ⟨r, hrR⟩ := splitCells_nonempty hR
        exact disjoint_left.mp hAR (hRP hrR) hrR, hAD⟩
    · rintro ⟨hAP, hAD⟩
      refine ⟨hAD, ?_⟩
      have hp := cellDirs_pairwise_disjoint hl hB
      exact (hp hAD hPD hAP).mono Subset.rfl hRP
  rw [hfilter, card_erase_of_mem hPD]
  have hpos : 0 < (cellDirs L B).card := card_pos.mpr ⟨P, hPD⟩
  omega

private theorem rooted_subset_compl_of_disjoint {A B : Finset V}
    (h : Disjoint A B) : B ⊆ Aᶜ := by
  intro i hi
  exact mem_compl.mpr fun hia => disjoint_left.mp h hia hi

/-- The children of a member of a finite laminar family. -/
def laminarChildren (F : Finset (Finset V)) (P : Finset V) : Finset (Finset V) :=
  F.filter fun C => C ⊂ P ∧
    ∀ Q ∈ F, C ⊂ Q → Q ⊂ P → False

/-- The maximal members of a finite family. -/
def laminarRoots (F : Finset (Finset V)) : Finset (Finset V) :=
  F.filter fun P => ∀ Q ∈ F, ¬ P ⊂ Q

/-- The minimal members of a finite family. -/
def laminarLeaves (F : Finset (Finset V)) : Finset (Finset V) :=
  F.filter fun P => ∀ C ∈ F, ¬ C ⊂ P

@[simp]
theorem mem_laminarChildren {F : Finset (Finset V)} {P C : Finset V} :
    C ∈ laminarChildren F P ↔ C ∈ F ∧ C ⊂ P ∧
      ∀ Q ∈ F, C ⊂ Q → Q ⊂ P → False := by
  simp [laminarChildren]

@[simp]
theorem mem_laminarRoots {F : Finset (Finset V)} {P : Finset V} :
    P ∈ laminarRoots F ↔ P ∈ F ∧ ∀ Q ∈ F, ¬ P ⊂ Q := by
  simp [laminarRoots]

@[simp]
theorem mem_laminarLeaves {F : Finset (Finset V)} {P : Finset V} :
    P ∈ laminarLeaves F ↔ P ∈ F ∧ ∀ C ∈ F, ¬ C ⊂ P := by
  simp [laminarLeaves]

theorem laminarChildren_unique_parent {F : Finset (Finset V)}
    (hn : ∀ S ∈ F, S.Nonempty)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    {P Q C : Finset V} (hPF : P ∈ F) (hQF : Q ∈ F)
    (hCP : C ∈ laminarChildren F P)
    (hCQ : C ∈ laminarChildren F Q) : P = Q := by
  have hCPm := mem_laminarChildren.mp hCP
  have hCQm := mem_laminarChildren.mp hCQ
  rcases hl P hPF Q hQF with h | h | h
  · obtain ⟨c, hcC⟩ := hn C hCPm.1
    exact (disjoint_left.mp h (hCPm.2.1.subset hcC) (hCQm.2.1.subset hcC)).elim
  · by_cases hEq : P = Q
    · exact hEq
    · have hPQ : P ⊂ Q := _root_.ssubset_iff_subset_ne.mpr ⟨h, hEq⟩
      exact (hCQm.2.2 P hPF hCPm.2.1 hPQ).elim
  · by_cases hEq : Q = P
    · exact hEq.symm
    · have hQP : Q ⊂ P := _root_.ssubset_iff_subset_ne.mpr ⟨h, hEq⟩
      exact (hCPm.2.2 Q hQF hCQm.2.1 hQP).elim

theorem laminarChildren_pairwise_disjoint {F : Finset (Finset V)}
    (hn : ∀ S ∈ F, S.Nonempty)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    (F : Set (Finset V)).PairwiseDisjoint (laminarChildren F) := by
  intro P hPF Q hQF hne
  apply disjoint_left.mpr
  intro C hCP hCQ
  exact hne (laminarChildren_unique_parent hn hl hPF hQF hCP hCQ)

theorem exists_laminar_parent {F : Finset (Finset V)} {C : Finset V}
    (hCF : C ∈ F) (hC : C ∉ laminarRoots F) :
    ∃ P ∈ F, C ∈ laminarChildren F P := by
  simp only [laminarRoots, mem_filter, not_and, not_forall, not_not] at hC
  obtain ⟨P₀, hP₀F, hCP₀⟩ := hC hCF
  let G := F.filter fun P => C ⊂ P
  have hG : G.Nonempty := ⟨P₀, mem_filter.mpr ⟨hP₀F, hCP₀⟩⟩
  obtain ⟨P, hPG, hmin⟩ := exists_min_image G card hG
  have hPF : P ∈ F := (mem_filter.mp hPG).1
  have hCP : C ⊂ P := (mem_filter.mp hPG).2
  refine ⟨P, hPF, mem_laminarChildren.mpr ⟨hCF, hCP, ?_⟩⟩
  intro Q hQF hCQ hQP
  have hQG : Q ∈ G := mem_filter.mpr ⟨hQF, hCQ⟩
  have hle := hmin Q hQG
  exact (Nat.not_lt_of_ge hle (card_lt_card hQP)).elim

theorem biUnion_laminarChildren {F : Finset (Finset V)} :
    F.biUnion (laminarChildren F) = F \ laminarRoots F := by
  ext C
  simp only [mem_biUnion, mem_sdiff]
  constructor
  · rintro ⟨P, hPF, hCP⟩
    refine ⟨(mem_laminarChildren.mp hCP).1, ?_⟩
    intro hCR
    exact ((mem_laminarRoots.mp hCR).2 P hPF)
      (mem_laminarChildren.mp hCP).2.1
  · rintro ⟨hCF, hCR⟩
    obtain ⟨P, hPF, hCP⟩ := exists_laminar_parent hCF hCR
    exact ⟨P, hPF, hCP⟩

theorem sum_laminarChildren_card {F : Finset (Finset V)}
    (hn : ∀ S ∈ F, S.Nonempty)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    ∑ P ∈ F, (laminarChildren F P).card = F.card - (laminarRoots F).card := by
  rw [← card_biUnion (laminarChildren_pairwise_disjoint hn hl)]
  rw [biUnion_laminarChildren, card_sdiff]
  exact filter_subset _ _

theorem exists_laminar_child {F : Finset (Finset V)} {P : Finset V}
    (hPF : P ∈ F) (hP : P ∉ laminarLeaves F) :
    ∃ C ∈ laminarChildren F P, True := by
  simp only [laminarLeaves, mem_filter, not_and, not_forall, not_not] at hP
  obtain ⟨C₀, hC₀F, hC₀P⟩ := hP hPF
  let G := F.filter fun C => C ⊂ P
  have hG : G.Nonempty := ⟨C₀, mem_filter.mpr ⟨hC₀F, hC₀P⟩⟩
  obtain ⟨C, hCG, hmax⟩ := exists_max_image G card hG
  have hCF : C ∈ F := (mem_filter.mp hCG).1
  have hCP : C ⊂ P := (mem_filter.mp hCG).2
  refine ⟨C, mem_laminarChildren.mpr ⟨hCF, hCP, ?_⟩, trivial⟩
  intro Q hQF hCQ hQP
  have hQG : Q ∈ G := mem_filter.mpr ⟨hQF, hQP⟩
  have hle := hmax Q hQG
  exact (Nat.not_lt_of_ge hle (card_lt_card hCQ)).elim

theorem laminarChildren_nonempty_iff {F : Finset (Finset V)} {P : Finset V}
    (hPF : P ∈ F) :
    (laminarChildren F P).Nonempty ↔ P ∉ laminarLeaves F := by
  constructor
  · rintro ⟨C, hC⟩ hPL
    exact ((mem_laminarLeaves.mp hPL).2 C (mem_laminarChildren.mp hC).1)
      (mem_laminarChildren.mp hC).2.1
  · intro hPL
    obtain ⟨C, hC, -⟩ := exists_laminar_child hPF hPL
    exact ⟨C, hC⟩

/-- The branch excess of a finite laminar forest. -/
def laminarBranchExcess (F : Finset (Finset V)) : ℕ :=
  ∑ P ∈ F, ((laminarChildren F P).card - 1)

theorem laminarBranchExcess_balance {F : Finset (Finset V)}
    (hn : ∀ S ∈ F, S.Nonempty)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    laminarBranchExcess F + (laminarRoots F).card = (laminarLeaves F).card := by
  have hroot : laminarRoots F ⊆ F := filter_subset _ _
  have hleaf : laminarLeaves F ⊆ F := filter_subset _ _
  have hpoint : ∀ P ∈ F,
      ((laminarChildren F P).card - 1) +
          (if P ∈ laminarLeaves F then 0 else 1) =
        (laminarChildren F P).card := by
    intro P hPF
    by_cases hPL : P ∈ laminarLeaves F
    · have hempty : laminarChildren F P = ∅ := by
        exact not_nonempty_iff_eq_empty.mp
          ((laminarChildren_nonempty_iff hPF).not.mpr (not_not.mpr hPL))
      simp [hPL, hempty]
    · have hpos : 0 < (laminarChildren F P).card :=
        card_pos.mpr ((laminarChildren_nonempty_iff hPF).mpr hPL)
      simp [hPL]
      omega
  have hsum : laminarBranchExcess F + (F \ laminarLeaves F).card =
      ∑ P ∈ F, (laminarChildren F P).card := by
    unfold laminarBranchExcess
    have hcard : (F \ laminarLeaves F).card =
        ∑ P ∈ F, if P ∈ laminarLeaves F then 0 else 1 := by
      calc
        (F \ laminarLeaves F).card =
            (F.filter fun P => P ∉ laminarLeaves F).card := by
              congr 1
              ext P
              simp
        _ = ∑ P ∈ F, if P ∉ laminarLeaves F then 1 else 0 := by
              rw [sum_boole]
              norm_num
        _ = ∑ P ∈ F, if P ∈ laminarLeaves F then 0 else 1 := by
              apply sum_congr rfl
              intro P hPF
              by_cases h : P ∈ laminarLeaves F <;> simp [h]
    rw [hcard]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro P hPF
    simpa using hpoint P hPF
  rw [sum_laminarChildren_card hn hl] at hsum
  rw [card_sdiff hleaf] at hsum
  have hrle := card_le_card hroot
  have hlle := card_le_card hleaf
  omega

theorem splitSide_mem_of_away_root {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S) {R A : Finset V}
    (hrR : r ∈ R) (hA : A ∈ splitSides L) (hAR : Disjoint A R) : A ∈ L := by
  rcases splitSide_mem_or_compl_mem hA with hAL | hAcL
  · exact hAL
  · have hrAc : r ∉ Aᶜ := (hm Aᶜ hAcL).2
    have hrA : r ∈ A := by simpa using hrAc
    exact (disjoint_left.mp hAR hrA hrR).elim

theorem original_side_away_root {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S) {R S : Finset V}
    (hR : R ∈ splitCells L) (hrR : r ∈ R) (hSL : S ∈ L) :
    Disjoint S R := by
  have hSS : S ∈ splitSides L :=
    mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
  rcases splitSide_cell_uniform hR hSS with h | h
  · exact ((hm S hSL).2 (h hrR)).elim
  · exact h.symm

theorem root_dirs_eq_laminarRoots {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S) {R : Finset V}
    (hR : R ∈ splitCells L) (hrR : r ∈ R) :
    rootedDirs L R R = laminarRoots L.toFinset := by
  ext A
  constructor
  · intro hA
    have hAm := mem_filter.mp hA
    have hAL : A ∈ L := splitSide_mem_of_away_root hm hrR
      (mem_cellDirs.mp hAm.1).1 hAm.2
    apply mem_laminarRoots.mpr
    refine ⟨Multiset.mem_toFinset.mpr hAL, ?_⟩
    intro Q hQF hAQ
    have hQL : Q ∈ L := Multiset.mem_toFinset.mp hQF
    have hQR : Disjoint Q R := original_side_away_root hm hR hrR hQL
    have hQA := (mem_cellDirs.mp hAm.1).2.2 Q
      (mem_union_left _ hQF) hQR hAQ.subset
    exact hAQ.ne (Subset.antisymm hAQ.subset hQA)
  · intro hA
    have hAm := mem_laminarRoots.mp hA
    have hAL : A ∈ L := Multiset.mem_toFinset.mp hAm.1
    have hAR : Disjoint A R := original_side_away_root hm hR hrR hAL
    apply mem_filter.mpr
    refine ⟨mem_cellDirs.mpr ⟨mem_union_left _ hAm.1, hAR, ?_⟩, hAR⟩
    intro C hCS hCR hAC
    have hCL : C ∈ L := splitSide_mem_of_away_root hm hrR hCS hCR
    have hCF : C ∈ L.toFinset := Multiset.mem_toFinset.mpr hCL
    by_cases hEq : A = C
    · exact hEq ▸ Subset.rfl
    · exact (hAm.2 C hCF
        (_root_.ssubset_iff_subset_ne.mpr ⟨hAC, hEq⟩)).elim

theorem exists_parent_for_cell {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {R B : Finset V}
    (hR : R ∈ splitCells L) (hrR : r ∈ R)
    (hB : B ∈ splitCells L) (hne : B ≠ R) :
    ∃ P ∈ L.toFinset, B ⊆ P ∧
      rootedDirs L R B = laminarChildren L.toFinset P := by
  have hBR : Disjoint B R := splitCells_disjoint hB hR hne
  have hrB : r ∉ B := fun hrB => disjoint_left.mp hBR hrB hrR
  have hrBc : r ∈ Bᶜ := mem_compl.mpr hrB
  rw [← cellDirs_cover hB] at hrBc
  obtain ⟨Q, hQD, hrQ⟩ := mem_biUnion.mp hrBc
  have hQcL : Qᶜ ∈ L := by
    rcases splitSide_mem_or_compl_mem (mem_cellDirs.mp hQD).1 with hQL | hQcL
    · exact ((hm Q hQL).2 hrQ).elim
    · exact hQcL
  have hBQc : B ⊆ Qᶜ := fun i hiB =>
    mem_compl.mpr fun hiQ => disjoint_left.mp (mem_cellDirs.mp hQD).2.1 hiQ hiB
  let G := L.toFinset.filter fun P => B ⊆ P
  have hG : G.Nonempty :=
    ⟨Qᶜ, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hQcL, hBQc⟩⟩
  obtain ⟨P, hPG, hmin⟩ := exists_min_image G card hG
  have hPF : P ∈ L.toFinset := (mem_filter.mp hPG).1
  have hBP : B ⊆ P := (mem_filter.mp hPG).2
  have hPL : P ∈ L := Multiset.mem_toFinset.mp hPF
  have hrP : r ∉ P := (hm P hPL).2
  have hproper_disjoint : ∀ C ∈ L.toFinset, C ⊂ P → Disjoint C B := by
    intro C hCF hCP
    have hCS : C ∈ splitSides L := mem_union_left _ hCF
    rcases splitSide_cell_uniform hB hCS with hBC | hCB
    · have hCG : C ∈ G := mem_filter.mpr ⟨hCF, hBC⟩
      have hle := hmin C hCG
      exact (Nat.not_lt_of_ge hle (card_lt_card hCP)).elim
    · exact hCB.symm
  refine ⟨P, hPF, hBP, ?_⟩
  ext A
  constructor
  · intro hA
    have hAm := mem_filter.mp hA
    have hAL : A ∈ L := splitSide_mem_of_away_root hm hrR
      (mem_cellDirs.mp hAm.1).1 hAm.2
    have hAF : A ∈ L.toFinset := Multiset.mem_toFinset.mpr hAL
    have hAB : Disjoint A B := (mem_cellDirs.mp hAm.1).2.1
    have hAP : A ⊆ P := by
      rcases hl A hAL P hPL with h | h | h
      · have hAPc : A ⊆ Pᶜ := rooted_subset_compl_of_disjoint h.symm
        have hPcB : Disjoint Pᶜ B := disjoint_left.mpr fun i hiPc hiB =>
          mem_compl.mp hiPc (hBP hiB)
        have hPcA := (mem_cellDirs.mp hAm.1).2.2 Pᶜ
          (compl_mem_splitSides.mpr (mem_union_left _ hPF)) hPcB hAPc
        have hrPc : r ∈ Pᶜ := mem_compl.mpr hrP
        exact (disjoint_left.mp hAm.2 (hPcA hrPc) hrR).elim
      · exact h
      · obtain ⟨b, hbB⟩ := splitCells_nonempty hB
        exact (disjoint_left.mp hAB (h (hBP hbB)) hbB).elim
    have hAneP : A ≠ P := fun hEq => by
      obtain ⟨b, hbB⟩ := splitCells_nonempty hB
      exact disjoint_left.mp hAB (hEq ▸ hBP hbB) hbB
    apply mem_laminarChildren.mpr
    refine ⟨hAF, _root_.ssubset_iff_subset_ne.mpr ⟨hAP, hAneP⟩, ?_⟩
    intro C hCF hAC hCP
    have hCB : Disjoint C B := hproper_disjoint C hCF hCP
    have hCA := (mem_cellDirs.mp hAm.1).2.2 C
      (mem_union_left _ hCF) hCB hAC.subset
    exact hAC.ne (Subset.antisymm hAC.subset hCA)
  · intro hA
    have hAm := mem_laminarChildren.mp hA
    have hAL : A ∈ L := Multiset.mem_toFinset.mp hAm.1
    have hAB : Disjoint A B := hproper_disjoint A hAm.1 hAm.2.1
    have hAR : Disjoint A R := original_side_away_root hm hR hrR hAL
    apply mem_filter.mpr
    refine ⟨mem_cellDirs.mpr ⟨mem_union_left _ hAm.1, hAB, ?_⟩, hAR⟩
    intro C hCS hCB hAC
    have hCR : Disjoint C R := by
      rcases splitSide_cell_uniform hR hCS with hRC | hRC
      · obtain ⟨c, hcA⟩ := splitSide_nonempty hm
          (mem_union_left _ hAm.1)
        have hcC : c ∈ C := hAC hcA
        obtain ⟨b, hbB⟩ := splitCells_nonempty hB
        have hbC : b ∉ C := fun hbC => disjoint_left.mp hCB hbC hbB
        have hCcL : Cᶜ ∈ L := by
          rcases splitSide_mem_or_compl_mem hCS with hCL | hCcL
          · exact ((hm C hCL).2 (hRC hrR)).elim
          · exact hCcL
        have hBc : B ⊆ Cᶜ := fun i hiB =>
          mem_compl.mpr fun hiC => disjoint_left.mp hCB hiC hiB
        have hCcF : Cᶜ ∈ L.toFinset := Multiset.mem_toFinset.mpr hCcL
        have hCcG : Cᶜ ∈ G := mem_filter.mpr ⟨hCcF, hBc⟩
        have hPcard := hmin Cᶜ hCcG
        rcases hl P hPL Cᶜ hCcL with h | h | h
        · exact (disjoint_left.mp h (hBP hbB) (hBc hbB)).elim
        · have hPc : P ⊆ Cᶜ := h
          exact ((mem_compl.mp (hPc (hAm.2.1.subset hcA))) hcC).elim
        · by_cases hEq : Cᶜ = P
          · have : c ∈ Cᶜ := hEq ▸ hAm.2.1.subset hcA
            exact (mem_compl.mp this hcC).elim
          · have hss : Cᶜ ⊂ P :=
              _root_.ssubset_iff_subset_ne.mpr ⟨h, hEq⟩
            exact (Nat.not_lt_of_ge hPcard (card_lt_card hss)).elim
      · exact hRC.symm
    have hCL : C ∈ L := splitSide_mem_of_away_root hm hrR hCS hCR
    have hCF : C ∈ L.toFinset := Multiset.mem_toFinset.mpr hCL
    rcases hl C hCL P hPL with h | h | h
    · obtain ⟨a, haA⟩ := splitSide_nonempty hm (mem_union_left _ hAm.1)
      exact (disjoint_left.mp h (hAC haA) (hAm.2.1.subset haA)).elim
    · by_cases hEq : C = P
      · obtain ⟨b, hbB⟩ := splitCells_nonempty hB
        exact (disjoint_left.mp hCB (hEq ▸ hBP hbB) hbB).elim
      · have hCP : C ⊂ P := _root_.ssubset_iff_subset_ne.mpr ⟨h, hEq⟩
        by_cases hEqAC : A = C
        · exact hEqAC ▸ Subset.rfl
        · exact (hAm.2.2 C hCF
            (_root_.ssubset_iff_subset_ne.mpr ⟨hAC, hEqAC⟩) hCP).elim
    · obtain ⟨b, hbB⟩ := splitCells_nonempty hB
      exact (disjoint_left.mp hCB (h (hBP hbB)) hbB).elim

theorem laminarLeaf_terminal {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {P : Finset V} (hP : P ∈ laminarLeaves L.toFinset) :
    P ∈ terminalSides L := by
  have hPm := mem_laminarLeaves.mp hP
  have hPL : P ∈ L := Multiset.mem_toFinset.mp hPm.1
  have hPS : P ∈ splitSides L := mem_union_left _ hPm.1
  obtain ⟨T, hT, hTP⟩ := exists_terminal_subset hm hl hPS
  have hrT : r ∉ T := fun hrT => (hm P hPL).2 (hTP hrT)
  have hTL : T ∈ L := by
    rcases splitSide_mem_or_compl_mem hT.1 with hTL | hTcL
    · exact hTL
    · have : r ∈ T := by simpa using (hm Tᶜ hTcL).2
      exact (hrT this).elim
  have hTF : T ∈ L.toFinset := Multiset.mem_toFinset.mpr hTL
  have hEq : T = P := by
    by_cases hEq : T = P
    · exact hEq
    · exact (hPm.2 T hTF
        (_root_.ssubset_iff_subset_ne.mpr ⟨hTP, hEq⟩)).elim
  exact mem_terminalSides.mpr (hEq ▸ hT)

theorem laminarLeaves_subset_terminalSides {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    laminarLeaves L.toFinset ⊆ terminalSides L := by
  intro P hP
  exact laminarLeaf_terminal hm hl hP

theorem cell_parent_unique {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {R B C P : Finset V} (hB : B ∈ splitCells L)
    (hC : C ∈ splitCells L) (hPF : P ∈ L.toFinset)
    (hBP : B ⊆ P) (hCP : C ⊆ P)
    (hBD : rootedDirs L R B = laminarChildren L.toFinset P)
    (hCD : rootedDirs L R C = laminarChildren L.toFinset P) : B = C := by
  by_cases hchild : (laminarChildren L.toFinset P).Nonempty
  · obtain ⟨A, hA⟩ := hchild
    have hAB : A ∈ cellDirs L B :=
      rootedDirs_subset_dirs L R B (hBD.symm ▸ hA)
    have hAC : A ∈ cellDirs L C :=
      rootedDirs_subset_dirs L R C (hCD.symm ▸ hA)
    by_contra hne
    exact disjoint_left.mp (distinct_cells_dirs_disjoint hl hB hC hne) hAB hAC
  · have hleaf : P ∈ laminarLeaves L.toFinset := by
      exact not_not.mp ((laminarChildren_nonempty_iff hPF).not.mp hchild)
    have hPt : P ∈ terminalSides L := laminarLeaf_terminal hm hl hleaf
    have hPCell : P ∈ splitCells L :=
      terminalSide_mem_splitCells (mem_terminalSides.mp hPt)
    have hBPinter : ¬ Disjoint B P := by
      obtain ⟨b, hbB⟩ := splitCells_nonempty hB
      exact not_disjoint_iff.mpr ⟨b, hbB, hBP hbB⟩
    have hCPinter : ¬ Disjoint C P := by
      obtain ⟨c, hcC⟩ := splitCells_nonempty hC
      exact not_disjoint_iff.mpr ⟨c, hcC, hCP hcC⟩
    exact (splitCells_eq_of_inter hB hPCell hBPinter).trans
      (splitCells_eq_of_inter hC hPCell hCPinter).symm

theorem nonroot_branchExcess_le {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {R : Finset V} (hR : R ∈ splitCells L) (hrR : r ∈ R) :
    ∑ B ∈ (splitCells L).erase R, ((cellDirs L B).card - 2) ≤
      laminarBranchExcess L.toFinset := by
  let source := (splitCells L).erase R
  have hex : ∀ B : Finset V, ∃ P : Finset V, B ∈ source →
      P ∈ L.toFinset ∧ B ⊆ P ∧
        rootedDirs L R B = laminarChildren L.toFinset P := by
    intro B
    by_cases hB : B ∈ source
    · have hBcell : B ∈ splitCells L := mem_of_mem_erase hB
      have hne : B ≠ R := ne_of_mem_erase hB
      obtain ⟨P, hPF, hBP, hEq⟩ :=
        exists_parent_for_cell hm hl hR hrR hBcell hne
      exact ⟨P, fun _ => ⟨hPF, hBP, hEq⟩⟩
    · exact ⟨∅, fun h => (hB h).elim⟩
  choose parent hparent using hex
  have hparentF : ∀ B ∈ source, parent B ∈ L.toFinset :=
    fun B hB => (hparent B hB).1
  have hinj : Set.InjOn parent ↑source := by
    intro B hB C hC hEq
    have hBp := hparent B hB
    have hCp := hparent C hC
    apply cell_parent_unique hm hl (mem_of_mem_erase hB) (mem_of_mem_erase hC)
      hBp.1 hBp.2.1
    · simpa [hEq] using hCp.2.1
    · exact hBp.2.2
    · simpa [hEq] using hCp.2.2
  have hweight : ∀ B ∈ source,
      (cellDirs L B).card - 2 =
        (laminarChildren L.toFinset (parent B)).card - 1 := by
    intro B hB
    have hBp := hparent B hB
    have hcard := nonroot_rootedDirs_card hl hR (mem_of_mem_erase hB)
      (ne_of_mem_erase hB)
    rw [hBp.2.2] at hcard
    omega
  calc
    ∑ B ∈ (splitCells L).erase R, ((cellDirs L B).card - 2) =
        ∑ B ∈ source,
          ((laminarChildren L.toFinset (parent B)).card - 1) := by
            apply sum_congr rfl
            exact hweight
    _ = ∑ P ∈ source.image parent,
          ((laminarChildren L.toFinset P).card - 1) := by
            rw [sum_image hinj]
    _ ≤ ∑ P ∈ L.toFinset,
          ((laminarChildren L.toFinset P).card - 1) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro P hP
              obtain ⟨B, hB, rfl⟩ := mem_image.mp hP
              exact hparentF B hB
            · intro P hPF hPsource
              omega
    _ = laminarBranchExcess L.toFinset := by
          rfl

theorem laminarRoots_nonempty {F : Finset (Finset V)} (hF : F.Nonempty) :
    (laminarRoots F).Nonempty := by
  obtain ⟨P, hPF, hmax⟩ := exists_max_image F card hF
  refine ⟨P, mem_laminarRoots.mpr ⟨hPF, ?_⟩⟩
  intro Q hQF hPQ
  exact (Nat.not_lt_of_ge (hmax Q hQF) (card_lt_card hPQ)).elim

theorem terminalSides_card_lower {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {R : Finset V} (hR : R ∈ splitCells L) (hrR : r ∈ R) :
    (laminarLeaves L.toFinset).card +
        (if (laminarRoots L.toFinset).card = 1 then 1 else 0) ≤
      (terminalSides L).card := by
  by_cases hone : (laminarRoots L.toFinset).card = 1
  · have hdir : (cellDirs L R).card = 1 := by
      rw [← root_rootedDirs]
      rw [root_dirs_eq_laminarRoots hm hR hrR]
      exact hone
    have hRt : R ∈ terminalSides L :=
      mem_terminalSides.mpr (one_dir_terminal_cell hR hdir)
    have hRleaf : R ∉ laminarLeaves L.toFinset := by
      intro h
      have hRF : R ∈ L.toFinset := (mem_laminarLeaves.mp h).1
      have hRL : R ∈ L := Multiset.mem_toFinset.mp hRF
      exact (hm R hRL).2 hrR
    have hsub : insert R (laminarLeaves L.toFinset) ⊆ terminalSides L := by
      intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hRt
      · exact laminarLeaf_terminal hm hl hP
    have hcard := card_le_card hsub
    rw [card_insert_of_not_mem hRleaf] at hcard
    simpa [hone, add_comm] using hcard
  · have hcard := card_le_card (laminarLeaves_subset_terminalSides hm hl)
    simpa [hone] using hcard

theorem branch_count {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card) :
    branchExcess L ≤ (terminalSides L).card - 2 := by
  let R := splitCell L r
  have hR : R ∈ splitCells L := by simp [R, splitCells]
  have hrR : r ∈ R := self_mem_splitCell L r
  have hF : L.toFinset.Nonempty := by
    obtain ⟨S, hSL⟩ := Multiset.card_pos_iff_exists_mem.mp hL
    exact ⟨S, Multiset.mem_toFinset.mpr hSL⟩
  have hn : ∀ S ∈ L.toFinset, S.Nonempty := by
    intro S hSF
    have hlarge := (hm S (Multiset.mem_toFinset.mp hSF)).1.1
    exact card_pos.mp (lt_of_lt_of_le (by decide) hlarge)
  have hlF : ∀ A ∈ L.toFinset, ∀ B ∈ L.toFinset,
      Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
    intro A hAF B hBF
    exact hl A (Multiset.mem_toFinset.mp hAF) B (Multiset.mem_toFinset.mp hBF)
  have hrootsPos : 0 < (laminarRoots L.toFinset).card :=
    card_pos.mpr (laminarRoots_nonempty hF)
  have hbalance := laminarBranchExcess_balance hn hlF
  have hnonroot := nonroot_branchExcess_le hm hl hR hrR
  have hroot : (cellDirs L R).card = (laminarRoots L.toFinset).card := by
    rw [← root_rootedDirs]
    exact congrArg card (root_dirs_eq_laminarRoots hm hR hrR)
  have hsplit : branchExcess L =
      (∑ B ∈ (splitCells L).erase R, ((cellDirs L B).card - 2)) +
        ((cellDirs L R).card - 2) := by
    unfold branchExcess
    exact (sum_erase_add (splitCells L)
      (fun B => (cellDirs L B).card - 2) hR).symm
  have hterminal := terminalSides_card_lower hm hl hR hrR
  have hterminalTwo := terminalSides_two_le hm hl hL
  by_cases hone : (laminarRoots L.toFinset).card = 1
  · rw [hone] at hroot hbalance hterminal
    norm_num at hterminal
    rw [hsplit, hroot]
    simp only [Nat.reduceSubDiff, add_zero]
    omega
  · have hrootsTwo : 2 ≤ (laminarRoots L.toFinset).card := by omega
    simp only [if_neg hone, add_zero] at hterminal
    rw [hsplit, hroot]
    omega

#print axioms branch_count

#print axioms terminalSides_two_le
#print axioms nonroot_rootedDirs_card

end

end HalfCuts
