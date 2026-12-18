import StrictNeighbors

/-!
# Active zero-cost neighbors

The strict neighbor bound counts active vertices in one set.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

/-- Each active positive vertex needs a second label. Only a balanced full set can use one more label. -/
theorem active_neighbors {V : Type} [Fintype V] [DecidableEq V]
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hbudget : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x → 1 < objective (fun i j ↦ (f i j : ℝ)) x)
    (A P : Finset V) (z : V)
    (hzero : ∀ i ∈ A ∩ P, ∀ j, i ≠ j → f i j = 0 → j ∈ A ∧ j ∉ P) :
    2 * (A ∩ P).card + (if A.Nonempty then 1 else 0) ≤
      A.card + (A ∩ (if 2 * P.card = Fintype.card V then {z} else ∅)).card := by
  let I := A ∩ P
  let N := A \ P
  have hd : Disjoint I N := by
    exact disjoint_left.mpr fun i hi hN ↦ (mem_sdiff.mp hN).2 (mem_inter.mp hi).2
  have hcover : I ∪ N = A := by
    ext i
    by_cases hiA : i ∈ A <;> by_cases hiP : i ∈ P <;> simp [I, N, hiA, hiP]
  change 2 * I.card + _ ≤ _
  by_cases hI : I.Nonempty
  · have hz : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N := by
      intro i hi j hij hf
      exact mem_sdiff.mpr (hzero i hi j hij hf)
    have hb := TripleWeights.strict_neighbors hu hn f hfs hbudget hlow I N hd hI hz
    have hcard : A.card = I.card + N.card := by
      rw [← hcover, card_union_of_disjoint hd]
    have hne : A.Nonempty := hI.mono inter_subset_left
    rw [if_pos hne]
    by_cases hfull : A = univ
    · have hhalf := hb.1
      simp only [I, hfull, univ_inter, card_univ] at hhalf hcard ⊢
      split <;> simp <;> omega
    have hstrict := hb.2 (by rwa [hcover])
    omega
  · rw [not_nonempty_iff_eq_empty.mp hI]
    simp only [card_empty, mul_zero, zero_add]
    split
    · rename_i hne
      exact (Nat.succ_le_of_lt (card_pos.mpr hne)).trans (Nat.le_add_right _ _)
    exact Nat.zero_le _

#print axioms active_neighbors

end

end HalfCuts
