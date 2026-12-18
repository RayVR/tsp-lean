import NodeBudget

/-!
# A neutral leaf below four units

The terminal sides use two or more labels each. This converts the terminal
charge bound into a bound by the number of labels.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}
variable {L : Multiset (Finset V)} {r : V}

/-- The error and the label count bound the number of nonzero residues plus four. -/
theorem neutral_count (hu : TripleWeights U) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) :
    ((univ.filter fun i => ¬ k ∣ q i).card : ℝ) + 4 ≤
      weigh U (triError k q (lengthSum L)) + totalSpare U L + Fintype.card V := by
  let T := terminalSides L
  have hs : ∀ S ∈ L, large S := fun S hS => (hm S hS).1
  have hlarge (A : Finset V) (hA : A ∈ T) : 2 ≤ A.card := by
    exact (splitSide_large hs (mem_terminalSides.mp hA).1).1
  have hpair : (T : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact splitCells_disjoint
      (terminalSide_mem_splitCells (mem_terminalSides.mp hA))
      (terminalSide_mem_splitCells (mem_terminalSides.mp hB)) hne
  have hsumLower : 2 * T.card ≤ ∑ A ∈ T, A.card := by
    calc
      2 * T.card = ∑ _A ∈ T, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ T, A.card := sum_le_sum fun A hA => hlarge A hA
  have hsumUpper : (∑ A ∈ T, A.card) ≤ Fintype.card V := by
    have hcard : (T.biUnion id).card = ∑ A ∈ T, A.card := by
      simpa only [id_eq] using card_biUnion hpair
    rw [← hcard, ← card_univ]
    exact card_le_card (subset_univ _)
  have hterminalNat : 2 * T.card ≤ Fintype.card V := hsumLower.trans hsumUpper
  have hterminal : 2 * (T.card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hterminalNat
  have hcharge := terminal_charges hu hk q hm hl hL he
  dsimp only [T] at hterminal ⊢
  linarith

/-- Below four units of error and spare, some leaf weight is divisible by `k`. -/
theorem exists_neutral_leaf (hu : TripleWeights U) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hsmall : weigh U (triError k q (lengthSum L)) + totalSpare U L < 4) :
    ∃ i, k ∣ q i := by
  by_contra! hnone
  have hall : univ.filter (fun i => ¬ k ∣ q i) = (univ : Finset V) := by
    ext i
    simp [hnone i]
  have hcount := neutral_count hu hk q hm hl hL he
  rw [hall, card_univ] at hcount
  linarith

#print axioms neutral_count
#print axioms exists_neutral_leaf

end

end HalfCuts
