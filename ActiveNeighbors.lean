import StrictNeighbors

/-!
# Active zero-cost neighbors

The strict neighbor bound counts active vertices inside one set.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

/-- Active vertices use two labels each, with one more label for a proper set. -/
theorem active_neighbors {V : Type} [Fintype V] [DecidableEq V]
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hbudget : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x → 1 < objective (fun i j ↦ (f i j : ℝ)) x)
    (A P : Finset V)
    (hzero : ∀ i ∈ A ∩ P, ∀ j, i ≠ j → f i j = 0 → j ∈ A ∧ j ∉ P) :
    2 * (A ∩ P).card + (if A.Nonempty ∧ A ≠ univ then 1 else 0) ≤ A.card := by
  let I := A ∩ P
  let N := A \ P
  have hd : Disjoint I N := by
    exact disjoint_left.mpr fun i hi hN ↦ (mem_sdiff.mp hN).2 (mem_inter.mp hi).2
  have hcover : I ∪ N = A := by
    ext i
    by_cases hiA : i ∈ A <;> by_cases hiP : i ∈ P <;> simp [I, N, hiA, hiP]
  change 2 * I.card + (if A.Nonempty ∧ A ≠ univ then 1 else 0) ≤ A.card
  by_cases hI : I.Nonempty
  · have hz : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N := by
      intro i hi j hij hf
      exact mem_sdiff.mpr (hzero i hi j hij hf)
    have hb := TripleWeights.strict_neighbors hu hn f hfs hbudget hlow I N hd hI hz
    have hcard : A.card = I.card + N.card := by
      rw [← hcover, card_union_of_disjoint hd]
    by_cases hproper : A.Nonempty ∧ A ≠ univ
    · have hstrict : I.card < N.card := by
        apply hb.2
        rw [hcover]
        exact hproper.2
      rw [if_pos hproper]
      omega
    · rw [if_neg hproper]
      omega
  · have hzeroI : I = ∅ := not_nonempty_iff_eq_empty.mp hI
    by_cases hproper : A.Nonempty ∧ A ≠ univ
    · rw [hzeroI]
      simp only [card_empty, mul_zero, zero_add]
      rw [if_pos hproper]
      exact card_pos.mpr hproper.1
    · rw [hzeroI]
      simp [hproper]

#print axioms active_neighbors

end

end HalfCuts
