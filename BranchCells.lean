import TreeMetric

/-!
# Cells and directions in a laminar split tree

Zero split distance partitions the labels into cells. The maximal split sides
away from one cell are its tree directions.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The zero-distance cell represented by `i`. -/
def splitCell (L : Multiset (Finset V)) (i : V) : Finset V :=
  univ.filter fun j => lengthSum L i j = 0

/-- The finite partition into zero-distance cells. -/
def splitCells (L : Multiset (Finset V)) : Finset (Finset V) :=
  univ.image (splitCell L)

/-- The two orientations of each split in `L`. -/
def splitSides (L : Multiset (Finset V)) : Finset (Finset V) :=
  L.toFinset ∪ L.toFinset.image fun S => Sᶜ

/-- The inclusion-maximal split sides away from `B`. -/
def cellDirs (L : Multiset (Finset V)) (B : Finset V) : Finset (Finset V) :=
  (splitSides L).filter fun A =>
    Disjoint A B ∧
      ∀ C ∈ splitSides L, Disjoint C B → A ⊆ C → C ⊆ A

/-- A split side contained in one zero-distance cell. -/
def terminalSide (L : Multiset (Finset V)) (A : Finset V) : Prop :=
  A ∈ splitSides L ∧ A.Nonempty ∧
    ∀ i ∈ A, ∀ j ∈ A, lengthSum L i j = 0

@[simp]
theorem mem_splitCell {L : Multiset (Finset V)} {i j : V} :
    j ∈ splitCell L i ↔ lengthSum L i j = 0 := by
  simp [splitCell]

theorem self_mem_splitCell (L : Multiset (Finset V)) (i : V) :
    i ∈ splitCell L i := by
  simp [splitCell, lengthSum, across]

theorem splitCell_nonempty (L : Multiset (Finset V)) (i : V) :
    (splitCell L i).Nonempty :=
  ⟨i, self_mem_splitCell L i⟩

theorem mem_splitCells_iff {L : Multiset (Finset V)} {B : Finset V} :
    B ∈ splitCells L ↔ ∃ i, B = splitCell L i := by
  rw [splitCells, mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, mem_univ i, rfl⟩

omit [Fintype V] in
private theorem split_mem_iff_of_zero {L : Multiset (Finset V)} {u v : V}
    (h0 : lengthSum L u v = 0) {S : Finset V} (hS : S ∈ L) :
    u ∈ S ↔ v ∈ S := by
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hS
  rw [lengthSum_cons] at h0
  have ha : across S u v = 0 := by omega
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [across, hu, hv] at ha ⊢

theorem splitCell_inside_zero {L : Multiset (Finset V)} {i a b : V}
    (ha : a ∈ splitCell L i) (hb : b ∈ splitCell L i) :
    lengthSum L a b = 0 := by
  have hai : lengthSum L a i = 0 := by
    rw [length_symm]
    exact mem_splitCell.mp ha
  have hib : lengthSum L i b = 0 := mem_splitCell.mp hb
  have h := lengthSum_triangle L a i b
  omega

theorem splitCell_eq_of_mem {L : Multiset (Finset V)} {i j : V}
    (hji : j ∈ splitCell L i) : splitCell L j = splitCell L i := by
  ext v
  simp only [mem_splitCell]
  have hij : lengthSum L i j = 0 := mem_splitCell.mp hji
  have hji' : lengthSum L j i = 0 := by simpa [length_symm] using hij
  constructor
  · intro hjv
    have h := lengthSum_triangle L i j v
    omega
  · intro hiv
    have h := lengthSum_triangle L j i v
    omega

theorem splitCells_nonempty {L : Multiset (Finset V)} {B : Finset V}
    (hB : B ∈ splitCells L) : B.Nonempty := by
  obtain ⟨i, rfl⟩ := mem_splitCells_iff.mp hB
  exact splitCell_nonempty L i

theorem splitCells_inside_zero {L : Multiset (Finset V)} {B : Finset V}
    (hB : B ∈ splitCells L) {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    lengthSum L a b = 0 := by
  obtain ⟨i, rfl⟩ := mem_splitCells_iff.mp hB
  exact splitCell_inside_zero ha hb

theorem splitCells_eq_of_inter {L : Multiset (Finset V)} {A B : Finset V}
    (hA : A ∈ splitCells L) (hB : B ∈ splitCells L)
    (hAB : ¬ Disjoint A B) : A = B := by
  obtain ⟨i, rfl⟩ := mem_splitCells_iff.mp hA
  obtain ⟨j, rfl⟩ := mem_splitCells_iff.mp hB
  obtain ⟨v, hvi, hvj⟩ := not_disjoint_iff.mp hAB
  have hiv : lengthSum L i v = 0 := mem_splitCell.mp hvi
  have hvj' : lengthSum L v j = 0 := by
    rw [length_symm]
    exact mem_splitCell.mp hvj
  have hij : lengthSum L i j = 0 := by
    have h := lengthSum_triangle L i v j
    omega
  exact (splitCell_eq_of_mem (i := i) (j := j) (mem_splitCell.mpr hij)).symm

theorem splitCells_disjoint {L : Multiset (Finset V)} {A B : Finset V}
    (hA : A ∈ splitCells L) (hB : B ∈ splitCells L) (hne : A ≠ B) :
    Disjoint A B := by
  by_contra h
  exact hne (splitCells_eq_of_inter hA hB h)

theorem splitCells_cover (L : Multiset (Finset V)) :
    (splitCells L).biUnion id = univ := by
  apply eq_univ_of_forall
  intro i
  apply mem_biUnion.mpr
  exact ⟨splitCell L i, by simp [splitCells], self_mem_splitCell L i⟩

@[simp]
theorem compl_mem_splitSides {L : Multiset (Finset V)} {A : Finset V} :
    Aᶜ ∈ splitSides L ↔ A ∈ splitSides L := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨Aᶜ, h, by simp⟩)
    · obtain ⟨S, hS, hSA⟩ := mem_image.mp h
      have : S = A := by simpa using congrArg (fun T : Finset V => Tᶜ) hSA
      exact mem_union_left _ (this ▸ hS)
  · intro h
    rcases mem_union.mp h with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨A, h, rfl⟩)
    · obtain ⟨S, hS, hSA⟩ := mem_image.mp h
      have : S = Aᶜ := by simpa using congrArg (fun T : Finset V => Tᶜ) hSA
      exact mem_union_left _ (this ▸ hS)

theorem splitSide_mem_or_compl_mem {L : Multiset (Finset V)} {A : Finset V}
    (hA : A ∈ splitSides L) : A ∈ L ∨ Aᶜ ∈ L := by
  rcases mem_union.mp hA with h | h
  · exact Or.inl (Multiset.mem_toFinset.mp h)
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    exact Or.inr (by simpa using Multiset.mem_toFinset.mp hS)

theorem splitSide_nonempty {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S) {A : Finset V}
    (hA : A ∈ splitSides L) : A.Nonempty := by
  rcases splitSide_mem_or_compl_mem hA with h | h
  · exact card_pos.mp (lt_of_lt_of_le (by decide) (hm A h).1.1)
  · have hcard : 2 ≤ A.card := by simpa using (hm Aᶜ h).1.2
    exact card_pos.mp (by omega)

theorem splitSide_cell_uniform {L : Multiset (Finset V)} {B A : Finset V}
    (hB : B ∈ splitCells L) (hA : A ∈ splitSides L) :
    B ⊆ A ∨ Disjoint B A := by
  obtain ⟨i, rfl⟩ := mem_splitCells_iff.mp hB
  rcases splitSide_mem_or_compl_mem hA with h | h
  · by_cases hi : i ∈ A
    · left
      intro j hj
      exact (split_mem_iff_of_zero (mem_splitCell.mp hj) h).mp hi
    · right
      exact disjoint_left.mpr fun j hj hja =>
        hi ((split_mem_iff_of_zero (mem_splitCell.mp hj) h).mpr hja)
  · by_cases hi : i ∈ A
    · left
      intro j hj
      have hc := (split_mem_iff_of_zero (mem_splitCell.mp hj) h)
      simpa using (not_congr hc).mp (by simpa using hi)
    · right
      exact disjoint_left.mpr fun j hj hja => by
        have hc := split_mem_iff_of_zero (mem_splitCell.mp hj) h
        have hiC : i ∈ Aᶜ := by simpa using hi
        have hjC : j ∈ Aᶜ := hc.mp hiC
        have : j ∉ A := by simpa using hjC
        exact this hja

private theorem subset_compl_of_disjoint {A B : Finset V} (h : Disjoint A B) :
    B ⊆ Aᶜ := by
  intro i hi
  simp only [mem_compl]
  exact fun hia => disjoint_left.mp h hia hi

private theorem disjoint_of_subset_compl {A B : Finset V} (h : A ⊆ Bᶜ) :
    Disjoint A B := by
  exact disjoint_left.mpr fun i hiA hiB => (mem_compl.mp (h hiA)) hiB

private theorem away_sides_compatible {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {B A C : Finset V} (hB : B.Nonempty)
    (hA : A ∈ splitSides L) (hC : C ∈ splitSides L)
    (hAB : Disjoint A B) (hCB : Disjoint C B) :
    Disjoint A C ∨ A ⊆ C ∨ C ⊆ A := by
  have hBAc := subset_compl_of_disjoint hAB
  have hBCc := subset_compl_of_disjoint hCB
  rcases splitSide_mem_or_compl_mem hA with hAL | hAcL <;>
    rcases splitSide_mem_or_compl_mem hC with hCL | hCcL
  · exact hl A hAL C hCL
  · rcases hl A hAL Cᶜ hCcL with h | h | h
    · exact Or.inr (Or.inl fun i hi => by
        by_contra hiC
        exact disjoint_left.mp h hi (by simpa using hiC))
    · exact Or.inl (disjoint_of_subset_compl h)
    · exfalso
      obtain ⟨i, hiB⟩ := hB
      exact disjoint_left.mp hAB (h (hBCc hiB)) hiB
  · rcases hl Aᶜ hAcL C hCL with h | h | h
    · exact Or.inr (Or.inr fun i hi => by
        by_cases hiA : i ∈ A
        · exact hiA
        · exact (disjoint_left.mp h (by simp [hiA]) hi).elim)
    · exfalso
      obtain ⟨i, hiB⟩ := hB
      exact disjoint_left.mp hCB (h (hBAc hiB)) hiB
    · exact Or.inl (disjoint_of_subset_compl h).symm
  · rcases hl Aᶜ hAcL Cᶜ hCcL with h | h | h
    · exfalso
      obtain ⟨i, hiB⟩ := hB
      exact disjoint_left.mp h (hBAc hiB) (hBCc hiB)
    · exact Or.inr (Or.inr (compl_subset_compl.mp h))
    · exact Or.inr (Or.inl (compl_subset_compl.mp h))

theorem mem_cellDirs {L : Multiset (Finset V)} {B A : Finset V} :
    A ∈ cellDirs L B ↔
      A ∈ splitSides L ∧ Disjoint A B ∧
        ∀ C ∈ splitSides L, Disjoint C B → A ⊆ C → C ⊆ A := by
  simp [cellDirs]

theorem cellDirs_subset_splitSides (L : Multiset (Finset V)) (B : Finset V) :
    cellDirs L B ⊆ splitSides L := by
  intro A hA
  exact (mem_cellDirs.mp hA).1

private theorem exists_dir_superset {L : Multiset (Finset V)} {B A : Finset V}
    (hA : A ∈ splitSides L) (hAB : Disjoint A B) :
    ∃ C ∈ cellDirs L B, A ⊆ C := by
  let F := (splitSides L).filter fun C => Disjoint C B ∧ A ⊆ C
  have hF : F.Nonempty := ⟨A, by simp [F, hA, hAB]⟩
  obtain ⟨C, hCF, hmax⟩ := exists_max_image F card hF
  have hCS : C ∈ splitSides L := (mem_filter.mp hCF).1
  have hCB : Disjoint C B := (mem_filter.mp hCF).2.1
  have hAC : A ⊆ C := (mem_filter.mp hCF).2.2
  refine ⟨C, mem_cellDirs.mpr ⟨hCS, hCB, ?_⟩, hAC⟩
  intro D hDS hDB hCD
  have hDF : D ∈ F := mem_filter.mpr ⟨hDS, hDB, hAC.trans hCD⟩
  exact eq_of_subset_of_card_le hCD (hmax D hDF) ▸ Subset.rfl

omit [Fintype V] in
private theorem exists_separating_split {L : Multiset (Finset V)} {i j : V}
    (h : 0 < lengthSum L i j) : ∃ S ∈ L, across S i j = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum] at h
  | @cons S L ih =>
      rw [lengthSum_cons] at h
      by_cases hS : across S i j = 1
      · exact ⟨S, Multiset.mem_cons_self S L, hS⟩
      · have hz : across S i j = 0 := by
          unfold across at hS ⊢
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all
        have htail : 0 < lengthSum L i j := by omega
        obtain ⟨T, hTL, hT⟩ := ih htail
        exact ⟨T, Multiset.mem_cons_of_mem hTL, hT⟩

private theorem exists_away_side {L : Multiset (Finset V)} {B : Finset V}
    (hB : B ∈ splitCells L) {i j : V} (hi : i ∈ B) (hj : j ∉ B) :
    ∃ A ∈ splitSides L, Disjoint A B ∧ j ∈ A := by
  have hne : lengthSum L i j ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := mem_splitCells_iff.mp hB
    subst B
    have hki : i ∈ splitCell L k := hi
    have hEq : splitCell L i = splitCell L k := splitCell_eq_of_mem hki
    exact hj (hEq ▸ mem_splitCell.mpr hz)
  obtain ⟨S, hSL, hsep⟩ := exists_separating_split (Nat.pos_of_ne_zero hne)
  have hSside : S ∈ splitSides L :=
    mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
  have hScside : Sᶜ ∈ splitSides L := compl_mem_splitSides.mpr hSside
  have huS := splitSide_cell_uniform hB hSside
  by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
  · simp [across, hiS, hjS] at hsep
  · refine ⟨Sᶜ, hScside, ?_, by simp [hjS]⟩
    rcases huS with hBS | hBS
    · exact disjoint_left.mpr fun v hv hvc => (mem_compl.mp hv) (hBS hvc)
    · exact (disjoint_left.mp hBS hi hiS).elim
  · refine ⟨S, hSside, ?_, hjS⟩
    rcases huS with hBS | hBS
    · exact (hiS (hBS hi)).elim
    · exact hBS.symm
  · simp [across, hiS, hjS] at hsep

theorem splitCell_proper {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S) (hL : 0 < L.card)
    {B : Finset V} (hB : B ∈ splitCells L) : B ≠ univ := by
  obtain ⟨S, hSL⟩ := Multiset.card_pos_iff_exists_mem.mp hL
  obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (hm S hSL).1.1)
  obtain ⟨b, hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (hm S hSL).1.2)
  have hbS : b ∉ S := by simpa using hb
  have hSside : S ∈ splitSides L :=
    mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
  rcases splitSide_cell_uniform hB hSside with hBS | hBS
  · intro h
    have : b ∈ B := h.symm ▸ mem_univ b
    exact hbS (hBS this)
  · intro h
    have : a ∈ B := h.symm ▸ mem_univ a
    exact disjoint_left.mp hBS this ha

theorem cellDirs_cover {L : Multiset (Finset V)} {B : Finset V}
    (hB : B ∈ splitCells L) :
    (cellDirs L B).biUnion id = Bᶜ := by
  apply Subset.antisymm
  · intro j hj
    obtain ⟨A, hAD, hjA⟩ := mem_biUnion.mp hj
    exact subset_compl_of_disjoint (mem_cellDirs.mp hAD).2.1.symm hjA
  · intro j hj
    have hjB : j ∉ B := mem_compl.mp hj
    obtain ⟨i, hiB⟩ := splitCells_nonempty hB
    obtain ⟨A, hAS, hAB, hjA⟩ := exists_away_side hB hiB hjB
    obtain ⟨C, hCD, hAC⟩ := exists_dir_superset hAS hAB
    exact mem_biUnion.mpr ⟨C, hCD, hAC hjA⟩

theorem cellDirs_nonempty {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S) (hL : 0 < L.card)
    {B : Finset V} (hB : B ∈ splitCells L) : (cellDirs L B).Nonempty := by
  have hproper := splitCell_proper hm hL hB
  have hBc : Bᶜ.Nonempty := by
    by_contra hno
    apply hproper
    apply eq_univ_of_forall
    intro j
    by_contra hj
    exact hno ⟨j, by simpa using hj⟩
  obtain ⟨j, hj⟩ := hBc
  rw [← cellDirs_cover hB] at hj
  obtain ⟨A, hA, -⟩ := mem_biUnion.mp hj
  exact ⟨A, hA⟩

theorem cellDirs_pairwise_disjoint {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {B : Finset V} (hB : B ∈ splitCells L) :
    (cellDirs L B).toSet.Pairwise Disjoint := by
  intro A hAD C hCD hne
  have hAm := mem_cellDirs.mp hAD
  have hCm := mem_cellDirs.mp hCD
  rcases away_sides_compatible hl (splitCells_nonempty hB) hAm.1 hCm.1
      hAm.2.1 hCm.2.1 with h | h | h
  · exact h
  · exact (hne (Subset.antisymm h (hAm.2.2 C hCm.1 hCm.2.1 h))).elim
  · exact (hne (Subset.antisymm (hCm.2.2 A hAm.1 hAm.2.1 h) h)).elim

private theorem no_away_side_pair {L : Multiset (Finset V)} {B : Finset V}
    {j l : V}
    (hno : ∀ A ∈ cellDirs L B, ¬(j ∈ A ∧ l ∈ A))
    {S : Finset V} (hS : S ∈ splitSides L) (hSB : Disjoint S B) :
    ¬(j ∈ S ∧ l ∈ S) := by
  intro hjl
  obtain ⟨A, hAD, hSA⟩ := exists_dir_superset hS hSB
  exact hno A hAD ⟨hSA hjl.1, hSA hjl.2⟩

omit [Fintype V] in
private theorem length_identity_of_each {L : Multiset (Finset V)} {i j l : V}
    (h : ∀ S ∈ L, across S i j + across S i l = across S j l) :
    lengthSum L i j + lengthSum L i l = lengthSum L j l := by
  induction L using Multiset.induction_on with
  | empty => simp [lengthSum]
  | @cons S L ih =>
      have hS := h S (Multiset.mem_cons_self S L)
      have htail : ∀ T ∈ L, across T i j + across T i l = across T j l :=
        fun T hT => h T (Multiset.mem_cons_of_mem hT)
      have ihEq := ih htail
      rw [lengthSum_cons, lengthSum_cons, lengthSum_cons]
      omega

theorem cellDirs_length_identity {L : Multiset (Finset V)} {B : Finset V}
    (hB : B ∈ splitCells L) {i j l : V} (hi : i ∈ B)
    (hno : ∀ A ∈ cellDirs L B, ¬(j ∈ A ∧ l ∈ A)) :
    lengthSum L i j + lengthSum L i l = lengthSum L j l := by
  apply length_identity_of_each
  intro S hSL
  have hSside : S ∈ splitSides L :=
    mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
  have hScside : Sᶜ ∈ splitSides L := compl_mem_splitSides.mpr hSside
  rcases splitSide_cell_uniform hB hSside with hBS | hBS
  · have hiS : i ∈ S := hBS hi
    have hScB : Disjoint Sᶜ B := disjoint_left.mpr fun v hv hBv =>
      (mem_compl.mp hv) (hBS hBv)
    have hpair := no_away_side_pair hno hScside hScB
    by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
      simp [across, hiS, hjS, hlS] at hpair ⊢
  · have hiS : i ∉ S := fun hiS => disjoint_left.mp hBS hi hiS
    have hpair := no_away_side_pair hno hSside hBS.symm
    by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
      simp [across, hiS, hjS, hlS] at hpair ⊢

theorem distinct_cells_dirs_disjoint {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {B C : Finset V} (hB : B ∈ splitCells L) (hC : C ∈ splitCells L)
    (hne : B ≠ C) : Disjoint (cellDirs L B) (cellDirs L C) := by
  apply disjoint_left.mpr
  intro A hAB hAC
  have hBC : Disjoint B C := splitCells_disjoint hB hC hne
  obtain ⟨i, hiB⟩ := splitCells_nonempty hB
  obtain ⟨j, hjC⟩ := splitCells_nonempty hC
  have hjB : j ∉ B := fun hjB => disjoint_left.mp hBC hjB hjC
  obtain ⟨E, hES, hEB, hjE⟩ := exists_away_side hB hiB hjB
  have hCE : C ⊆ E := by
    rcases splitSide_cell_uniform hC hES with h | h
    · exact h
    · exact (disjoint_left.mp h hjC hjE).elim
  have hEcS : Eᶜ ∈ splitSides L := compl_mem_splitSides.mpr hES
  have hEcC : Disjoint Eᶜ C := disjoint_left.mpr fun v hvE hvC =>
    (mem_compl.mp hvE) (hCE hvC)
  have hAmB := mem_cellDirs.mp hAB
  have hAmC := mem_cellDirs.mp hAC
  rcases away_sides_compatible hl (splitCells_nonempty hB) hAmB.1 hES
      hAmB.2.1 hEB with hAE | hAE | hEA
  · have hAEc : A ⊆ Eᶜ := subset_compl_of_disjoint hAE.symm
    have hEcA := hAmC.2.2 Eᶜ hEcS hEcC hAEc
    have hBAc := subset_compl_of_disjoint hEB
    obtain ⟨b, hbB⟩ := splitCells_nonempty hB
    exact disjoint_left.mp hAmB.2.1 (hEcA (hBAc hbB)) hbB
  · have hEA' := hAmB.2.2 E hES hEB hAE
    obtain ⟨c, hcC⟩ := splitCells_nonempty hC
    exact disjoint_left.mp hAmC.2.1 (hEA' (hCE hcC)) hcC
  · obtain ⟨c, hcC⟩ := splitCells_nonempty hC
    exact disjoint_left.mp hAmC.2.1 (hEA (hCE hcC)) hcC

private theorem side_refinement {L : Multiset (Finset V)}
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A S : Finset V} (hA : A ∈ splitSides L) (hSL : S ∈ L)
    {i j : V} (hiA : i ∈ A) (hjA : j ∈ A) (hsep : across S i j = 1) :
    S ⊂ A ∨ Sᶜ ⊂ A := by
  have hrefine {x y : V} (hxA : x ∈ A) (hyA : y ∈ A)
      (hxS : x ∈ S) (hyS : y ∉ S) : S ⊂ A ∨ Sᶜ ⊂ A := by
    rcases splitSide_mem_or_compl_mem hA with hAL | hAcL
    · rcases hl A hAL S hSL with h | h | h
      · exact (disjoint_left.mp h hxA hxS).elim
      · exact (hyS (h hyA)).elim
      · exact Or.inl (_root_.ssubset_iff_subset_ne.mpr ⟨h, fun hEq =>
          hyS (hEq ▸ hyA)⟩)
    · rcases hl Aᶜ hAcL S hSL with h | h | h
      · have hSA : S ⊆ A := fun v hvS => by
          by_cases hvA : v ∈ A
          · exact hvA
          · exact (disjoint_left.mp h (by simp [hvA]) hvS).elim
        exact Or.inl (_root_.ssubset_iff_subset_ne.mpr ⟨hSA, fun hEq =>
          hyS (hEq ▸ hyA)⟩)
      · have hScA : Sᶜ ⊆ A := fun v hvSc => by
          by_cases hvA : v ∈ A
          · exact hvA
          · exact (mem_compl.mp hvSc (h (by simp [hvA]))).elim
        exact Or.inr (_root_.ssubset_iff_subset_ne.mpr ⟨hScA, fun hEq =>
          (mem_compl.mp (hEq ▸ hxA)) hxS⟩)
      · exact (mem_compl.mp (h hxS) hxA).elim
  by_cases hiS : i ∈ S
  · by_cases hjS : j ∈ S
    · simp [across, hiS, hjS] at hsep
    · exact hrefine hiA hjA hiS hjS
  · by_cases hjS : j ∈ S
    · exact hrefine hjA hiA hjS hiS
    · simp [across, hiS, hjS] at hsep

theorem exists_terminal_subset {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A : Finset V} (hA : A ∈ splitSides L) :
    ∃ T, terminalSide L T ∧ T ⊆ A := by
  let F := (splitSides L).filter fun T => T ⊆ A
  have hF : F.Nonempty := ⟨A, mem_filter.mpr ⟨hA, Subset.rfl⟩⟩
  obtain ⟨T, hTF, hmin⟩ := exists_min_image F card hF
  have hTS : T ∈ splitSides L := (mem_filter.mp hTF).1
  have hTA : T ⊆ A := (mem_filter.mp hTF).2
  have hTne : T.Nonempty := splitSide_nonempty hm hTS
  refine ⟨T, ⟨hTS, hTne, ?_⟩, hTA⟩
  intro i hiT j hjT
  by_contra hzero
  obtain ⟨S, hSL, hsep⟩ := exists_separating_split (Nat.pos_of_ne_zero hzero)
  rcases side_refinement hl hTS hSL hiT hjT hsep with hST | hST
  · have hSF : S ∈ F := mem_filter.mpr
      ⟨mem_union_left _ (Multiset.mem_toFinset.mpr hSL), hST.subset.trans hTA⟩
    have hle := hmin S hSF
    exact (Nat.not_lt_of_ge hle) (card_lt_card hST)
  · have hScF : Sᶜ ∈ F := mem_filter.mpr
      ⟨compl_mem_splitSides.mpr
        (mem_union_left _ (Multiset.mem_toFinset.mpr hSL)), hST.subset.trans hTA⟩
    have hle := hmin Sᶜ hScF
    exact (Nat.not_lt_of_ge hle) (card_lt_card hST)

#print axioms splitCells_cover
#print axioms cellDirs_cover
#print axioms cellDirs_length_identity
#print axioms distinct_cells_dirs_disjoint

end

end HalfCuts
