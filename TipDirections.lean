import NodeBudget

/-!
# Terminal sides in cell directions

Each cell direction contains terminal sides. A nonterminal direction with two
terminal descendants pays two units in the local direction count.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The terminal sides contained in one split side. -/
def terminalSidesInside (L : Multiset (Finset V)) (A : Finset V) :
    Finset (Finset V) :=
  (terminalSides L).filter fun T => T ⊆ A

@[simp]
theorem mem_terminalSidesInside {L : Multiset (Finset V)} {A T : Finset V} :
    T ∈ terminalSidesInside L A ↔ T ∈ terminalSides L ∧ T ⊆ A := by
  simp [terminalSidesInside]

/-- Every split side contains a terminal side. -/
theorem terminalSidesInside_nonempty {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A : Finset V} (hA : A ∈ splitSides L) :
    (terminalSidesInside L A).Nonempty := by
  obtain ⟨T, hT, hTA⟩ := exists_terminal_subset hm hl hA
  exact ⟨T, mem_terminalSidesInside.mpr ⟨mem_terminalSides.mpr hT, hTA⟩⟩

/-- A side with one terminal descendant has one immediate terminal child. -/
theorem sparse_nonterminal_chain {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A : Finset V} (hA : A ∈ splitSides L)
    (hAn : A ∉ terminalSides L)
    (hfew : (terminalSidesInside L A).card < 2) :
    ∃ T C : Finset V, T ∈ terminalSides L ∧ C ∈ splitSides L ∧
      T ⊂ C ∧ C ⊆ A ∧
      ∀ P ∈ splitSides L, P ⊂ C → P = T := by
  obtain ⟨T, hT⟩ := terminalSidesInside_nonempty hm hl hA
  have hTt : T ∈ terminalSides L := (mem_terminalSidesInside.mp hT).1
  have hTA : T ⊆ A := (mem_terminalSidesInside.mp hT).2
  have hTAne : T ≠ A := fun h ↦ hAn (h ▸ hTt)
  have hTssA : T ⊂ A := _root_.ssubset_iff_subset_ne.mpr ⟨hTA, hTAne⟩
  let F := (splitSides L).filter fun C ↦ T ⊂ C ∧ C ⊆ A
  have hAF : A ∈ F := mem_filter.mpr ⟨hA, hTssA, Subset.rfl⟩
  obtain ⟨C, hCF, hmin⟩ := exists_min_image F card ⟨A, hAF⟩
  have hCS : C ∈ splitSides L := (mem_filter.mp hCF).1
  have hTC : T ⊂ C := (mem_filter.mp hCF).2.1
  have hCA : C ⊆ A := (mem_filter.mp hCF).2.2
  have hunique {U : Finset V} (hU : U ∈ terminalSidesInside L A) : U = T := by
    by_contra hne
    have hsub : ({T, U} : Finset (Finset V)) ⊆ terminalSidesInside L A := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact hT
      · exact hU
    have hc := card_le_card hsub
    have htwo : 2 ≤ (terminalSidesInside L A).card := by
      simpa [hne, Ne.symm hne] using hc
    omega
  refine ⟨T, C, hTt, hCS, hTC, hCA, ?_⟩
  intro P hPS hPC
  obtain ⟨U, hUt, hUP⟩ := exists_terminal_subset hm hl hPS
  have hUA : U ⊆ A := hUP.trans (hPC.subset.trans hCA)
  have hUinside : U ∈ terminalSidesInside L A :=
    mem_terminalSidesInside.mpr ⟨mem_terminalSides.mpr hUt, hUA⟩
  have hUT : U = T := hunique hUinside
  have hTP : T ⊆ P := hUT ▸ hUP
  by_cases hPT : P = T
  · exact hPT
  · have hTssP : T ⊂ P :=
      _root_.ssubset_iff_subset_ne.mpr ⟨hTP, Ne.symm hPT⟩
    have hPF : P ∈ F := mem_filter.mpr
      ⟨hPS, hTssP, hPC.subset.trans hCA⟩
    exact ((Nat.not_lt_of_ge (hmin P hPF)) (card_lt_card hPC)).elim

/-- Two terminal descendants pay for each nonterminal cell direction. -/
theorem tip_directions_bound {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {B : Finset V} (hB : B ∈ splitCells L)
    (htwo : ∀ A ∈ splitSides L, A ∉ terminalSides L →
      2 ≤ (terminalSidesInside L A).card) :
    2 * (cellDirs L B).card ≤
      (terminalSides L).card + ((cellDirs L B) ∩ terminalSides L).card := by
  let D := cellDirs L B
  let T := terminalSides L
  let I := fun A ↦ terminalSidesInside L A
  have hpair : (D : Set (Finset V)).PairwiseDisjoint I := by
    intro A hAD C hCD hne
    apply disjoint_left.mpr
    intro Q hQA hQC
    have hQAt := mem_terminalSidesInside.mp hQA
    have hQCt := mem_terminalSidesInside.mp hQC
    obtain ⟨q, hqQ⟩ := (mem_terminalSides.mp hQAt.1).2.1
    have hAC : Disjoint A C := cellDirs_pairwise_disjoint hl hB hAD hCD hne
    exact disjoint_left.mp hAC (hQAt.2 hqQ) (hQCt.2 hqQ)
  have hunion : D.biUnion I ⊆ T := by
    intro Q hQ
    obtain ⟨A, -, hQA⟩ := mem_biUnion.mp hQ
    exact (mem_terminalSidesInside.mp hQA).1
  have hsum_upper : ∑ A ∈ D, (I A).card ≤ T.card := by
    calc
      _ = (D.biUnion I).card := (card_biUnion hpair).symm
      _ ≤ T.card := card_le_card hunion
  have hlocal (A : Finset V) (hAD : A ∈ D) :
      2 ≤ (I A).card + if A ∈ T then 1 else 0 := by
    have hAS : A ∈ splitSides L :=
      cellDirs_subset_splitSides L B hAD
    have hIne : (I A).Nonempty := terminalSidesInside_nonempty hm hl hAS
    by_cases hAT : A ∈ T
    · have hpos : 1 ≤ (I A).card := card_pos.mpr hIne
      simpa [hAT, add_comm] using Nat.add_le_add_right hpos 1
    · simpa [hAT] using htwo A hAS hAT
  have hindicator :
      (∑ A ∈ D, if A ∈ T then 1 else 0) = (D ∩ T).card := by
    rw [← card_filter]
    rfl
  have hsum_lower : 2 * D.card ≤ (∑ A ∈ D, (I A).card) + (D ∩ T).card := by
    calc
      2 * D.card = ∑ A ∈ D, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ D, ((I A).card + if A ∈ T then 1 else 0) :=
        sum_le_sum fun A hAD ↦ hlocal A hAD
      _ = (∑ A ∈ D, (I A).card) + (D ∩ T).card := by
        rw [sum_add_distrib, hindicator]
  dsimp [D, T] at hsum_lower hsum_upper ⊢
  omega

#print axioms terminalSidesInside_nonempty
#print axioms sparse_nonterminal_chain
#print axioms tip_directions_bound

end

end HalfCuts
