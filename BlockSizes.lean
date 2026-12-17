import PartitionCuts

/-!
# Block sizes

Each block has a minimum of two vertices.
A different block is a subset of the complement of the block and of the complement of each piece.
-/

namespace FractionalCuts

open Finset

/-- Each block and the complement of each piece obey `LargeSide`.
The vertex set has a minimum of four vertices. -/
theorem block_sizes {V I : Type} [Fintype V] [DecidableEq V] [Nontrivial I]
    (B : I → Finset (Finset V))
    (hs : ∀ i, Separated (B i))
    (hn : ∀ i, 2 ≤ (B i).card)
    (hb : ∀ i, ∀ A ∈ B i, A.Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j))) :
    (∀ i, LargeSide (covered (B i))) ∧
      (∀ i, ∀ A ∈ B i, LargeSide Aᶜ) ∧
      4 ≤ Fintype.card V := by
  have hcard : ∀ i, 2 ≤ (covered (B i)).card := by
    intro i
    have h1 : 1 < (B i).card := by
      have hi := hn i
      omega
    obtain ⟨A, hA, D, hD, hAD⟩ := Finset.one_lt_card.mp h1
    obtain ⟨a, ha⟩ := hb i A hA
    obtain ⟨d, hd'⟩ := hb i D hD
    have had : a ≠ d := by
      intro h
      subst h
      exact Finset.disjoint_left.mp (hs i A hA D hD hAD) ha hd'
    have hcov : 1 < (covered (B i)).card := Finset.one_lt_card.mpr
      ⟨a, Finset.mem_biUnion.mpr ⟨A, hA, ha⟩, d, Finset.mem_biUnion.mpr ⟨D, hD, hd'⟩, had⟩
    omega
  have hcompl : ∀ i, 2 ≤ (covered (B i))ᶜ.card := by
    intro i
    obtain ⟨j, hji⟩ := exists_ne i
    have hsub : covered (B j) ⊆ (covered (B i))ᶜ :=
      (hd j i hji).le_compl_right
    exact le_trans (hcard j) (Finset.card_le_card hsub)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨hcard i, ?_⟩
    intro huniv
    have h0 := hcompl i
    rw [huniv, Finset.compl_univ, Finset.card_empty] at h0
    omega
  · intro i A hA
    have hAsub : A ⊆ covered (B i) := Finset.subset_biUnion_of_mem id hA
    have hsub : (covered (B i))ᶜ ⊆ Aᶜ := Finset.compl_subset_compl.mpr hAsub
    refine ⟨le_trans (hcompl i) (Finset.card_le_card hsub), ?_⟩
    intro huniv
    obtain ⟨a, ha⟩ := hb i A hA
    have hac : a ∈ Aᶜ := by
      rw [huniv]
      exact Finset.mem_univ a
    exact (Finset.mem_compl.mp hac) ha
  · obtain ⟨i, _, _⟩ := exists_pair_ne I
    have hsum := card_add_card_compl (covered (B i))
    have h1 := hcard i
    have h2 := hcompl i
    omega

#print axioms block_sizes

end FractionalCuts
