import ParityResidual

/-!
# Strict neighbor bounds

Suppose that the projection costs less than two and each subtour point costs more than one.
In the graph of zero-cost edges, the neighbor count of an independent set bounds its cardinality.
Equality requires the set and its neighbors to include all vertices.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The zero-cost neighbor set bounds the cardinality of a nonempty independent set.
The inequality is strict when the two sets do not include all vertices. -/
theorem TripleWeights.strict_neighbors
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hbudget : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x →
      1 < objective (fun i j ↦ (f i j : ℝ)) x)
    (I N : Finset V) (hd : Disjoint I N) (hI : I.Nonempty)
    (hzero : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N) :
    I.card ≤ N.card ∧ (I ∪ N ≠ univ → I.card < N.card) := by
  classical
  let C : V → V → ℕ := fun i j ↦
    if i = j then f i j + 3 else f i j + 2
  let p : V → ℕ := fun i ↦ if i ∈ I then 3 else if i ∈ N then 1 else 2
  let S := I ∪ N
  let r := parityResidual C p
  have hCs (i j : V) : C i j = C j i := by
    unfold C
    by_cases hij : i = j
    · subst j
      rfl
    · rw [if_neg hij, if_neg (Ne.symm hij), hfs]
  have hle (i j : V) : p i + p j ≤ 2 * C i j := by
    by_cases hij : i = j
    · subst j
      unfold C p
      rw [if_pos rfl]
      by_cases hiI : i ∈ I <;> by_cases hiN : i ∈ N <;>
        simp [hiI, hiN] <;> omega
    by_cases hsmall : p i + p j ≤ 4
    · unfold C
      rw [if_neg hij]
      omega
    have hfpos : 1 ≤ f i j := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hfzero
      by_cases hiI : i ∈ I
      · have hjN := hzero i hiI j hij hfzero
        have hjI : j ∉ I := fun h ↦ Finset.disjoint_left.mp hd h hjN
        exact hsmall (by simp [p, hiI, hjI, hjN])
      by_cases hjI : j ∈ I
      · have hiN := hzero j hjI i (Ne.symm hij) (by rw [hfs]; exact hfzero)
        exact hsmall (by simp [p, hiI, hjI, hiN])
      exact hsmall (by simp [p, hiI, hjI]; split <;> split <;> omega)
    have hpi : p i ≤ 3 := by
      by_cases hiI : i ∈ I
      · simp [p, hiI]
      · by_cases hiN : i ∈ N <;> simp [p, hiI, hiN]
    have hpj : p j ≤ 3 := by
      by_cases hjI : j ∈ I
      · simp [p, hjI]
      · by_cases hjN : j ∈ N <;> simp [p, hjI, hjN]
    unfold C
    rw [if_neg hij]
    omega
  have hpSum :
      (∑ i, (p i : ℝ)) =
        2 * (Fintype.card V : ℝ) + (I.card : ℝ) - (N.card : ℝ) := by
    have hp (i : V) : (p i : ℝ) =
        2 + (if i ∈ I then 1 else 0) - (if i ∈ N then 1 else 0) := by
      unfold p
      by_cases hiI : i ∈ I <;> by_cases hiN : i ∈ N
      · exact (Finset.disjoint_left.mp hd hiI hiN).elim
      all_goals simp [hiI, hiN] <;> norm_num
    simp_rw [hp, sum_sub_distrib, sum_add_distrib]
    simp
    ring
  have hCvalue (x : V → V → ℝ) (hx : SubtourFeasible x) :
      objective (fun i j ↦ (C i j : ℝ)) x =
        objective (fun i j ↦ (f i j : ℝ)) x +
          2 * (Fintype.card V : ℝ) := by
    have heq : objective (fun i j ↦ (C i j : ℝ)) x =
        objective (fun i j ↦ (f i j : ℝ) + 2) x := by
      unfold objective
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp [C, hx.diag_zero]
      · simp [C, hij]
    rw [heq, objective_add]
    have hc : objective (fun _ _ : V ↦ (2 : ℝ)) x =
        2 * (Fintype.card V : ℝ) := by simpa using objective_const hx 2
    rw [hc]
  have hodd : oddPriceSet p = S := by
    ext i
    simp only [oddPriceSet, mem_filter, mem_univ, true_and, Nat.odd_iff, S]
    unfold p
    by_cases hiI : i ∈ I <;> by_cases hiN : i ∈ N
    · exact (Finset.disjoint_left.mp hd hiI hiN).elim
    all_goals simp [hiI, hiN]
  have hrs (i j : V) : r i j = r j i := by
    unfold r parityResidual
    rw [hCs, add_comm (p i)]
  have hidentity (x : V → V → ℝ) (hx : SubtourFeasible x) :
      objective (fun i j ↦ (f i j : ℝ)) x =
        (I.card : ℝ) - (N.card : ℝ) + cutWeight x S / 2 +
          objective (fun i j ↦ (r i j : ℝ)) x := by
    have hv := SubtourFeasible.parity_residual_value hx C p hle
    rw [hCvalue x hx, hpSum, hodd] at hv
    linarith
  have hresNonneg (x : V → V → ℝ) (hx : SubtourFeasible x) :
      0 ≤ objective (fun i j ↦ (r i j : ℝ)) x :=
    objective_nonneg_of_entries hx fun _ _ ↦ Nat.cast_nonneg _
  have hSnonempty : S.Nonempty := hI.mono (subset_union_left)
  have hcard : I.card ≤ N.card := by
    apply Nat.le_of_not_gt
    intro hgt
    by_cases hproper : S ≠ univ
    · have hcut := hu.feasible.subtour S hSnonempty hproper
      have hid := hidentity (used U) hu.feasible
      have hres := hresNonneg (used U) hu.feasible
      have hdiffCast : (N.card : ℝ) + 1 ≤ (I.card : ℝ) := by
        exact_mod_cast (show N.card + 1 ≤ I.card by omega)
      have hdiff : (1 : ℝ) ≤ (I.card : ℝ) - (N.card : ℝ) := by
        linarith
      linarith
    · have hS : S = univ := not_ne_iff.mp hproper
      have hcut : cutWeight (used U) S = 0 := by
        simp [hS, cutWeight, crossWeight]
      have hid := hidentity (used U) hu.feasible
      have hres := hresNonneg (used U) hu.feasible
      have hdiff : I.card = N.card + 1 := by
        have hleDiff : I.card ≤ N.card + 1 := by
          apply Nat.le_of_not_gt
          intro hlarge
          have hcast : (N.card : ℝ) + 2 ≤ (I.card : ℝ) := by
            exact_mod_cast (show N.card + 2 ≤ I.card by omega)
          have hreal : (2 : ℝ) ≤ (I.card : ℝ) - (N.card : ℝ) := by
            linarith
          linarith
        omega
      have hrlt : objective (fun i j ↦ (r i j : ℝ)) (used U) < 1 := by
        have hcast : (I.card : ℝ) = (N.card : ℝ) + 1 := by exact_mod_cast hdiff
        have hreal : (I.card : ℝ) - (N.card : ℝ) = 1 := by linarith
        linarith
      obtain ⟨x, hx, hz, _⟩ := below_one hu hn r hrs hrlt
      have hcutx : cutWeight x S = 0 := by simp [hS, cutWeight, crossWeight]
      have hidX := hidentity x hx
      have hvalue : objective (fun i j ↦ (f i j : ℝ)) x = 1 := by
        have hcast : (I.card : ℝ) = (N.card : ℝ) + 1 := by exact_mod_cast hdiff
        have hreal : (I.card : ℝ) - (N.card : ℝ) = 1 := by linarith
        linarith
      exact (hlow x hx).ne hvalue.symm
  refine ⟨hcard, ?_⟩
  intro hproper
  apply Nat.lt_of_le_of_ne hcard
  intro heq
  have hid := hidentity (used U) hu.feasible
  have htight : cutWeight (used U) S +
      2 * objective (fun i j ↦ (r i j : ℝ)) (used U) < 4 := by
    have hcast : (I.card : ℝ) = (N.card : ℝ) := by exact_mod_cast heq
    have hreal : (I.card : ℝ) - (N.card : ℝ) = 0 := by linarith
    linarith
  obtain ⟨x, hx, hcut, hz, _⟩ :=
    TripleWeights.tight_shore hu hn r hrs S hSnonempty hproper htight
  have hidX := hidentity x hx
  have hcast : (I.card : ℝ) = (N.card : ℝ) := by exact_mod_cast heq
  have hreal : (I.card : ℝ) - (N.card : ℝ) = 0 := by linarith
  have hvalue : objective (fun i j ↦ (f i j : ℝ)) x = 1 := by
    rw [hcut, hz] at hidX
    linarith
  exact (hlow x hx).ne hvalue.symm

/-- Each vertex has two or more distinct zero-cost neighbors. -/
theorem TripleWeights.two_zero_neighbors
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hbudget : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x →
      1 < objective (fun i j ↦ (f i j : ℝ)) x)
    (i : V) :
    2 ≤ (univ.filter fun j ↦ j ≠ i ∧ f i j = 0).card := by
  classical
  let N := univ.filter fun j ↦ j ≠ i ∧ f i j = 0
  have hd : Disjoint ({i} : Finset V) N := by
    rw [Finset.disjoint_left]
    intro j hj hN
    have hji : j = i := by simpa using hj
    exact (mem_filter.mp hN).2.1 hji
  have hzero : ∀ a ∈ ({i} : Finset V), ∀ j, a ≠ j → f a j = 0 → j ∈ N := by
    intro a ha j haj hf
    have hai : a = i := by simpa using ha
    subst a
    exact mem_filter.mpr ⟨mem_univ _, haj.symm, hf⟩
  have hbound := HalfCuts.TripleWeights.strict_neighbors hu hn f hfs hbudget hlow {i} N hd
    (singleton_nonempty i) hzero
  by_cases hproper : ({i} : Finset V) ∪ N ≠ univ
  · have hs := hbound.2 hproper
    simpa [N] using hs
  · have hcover : ({i} : Finset V) ∪ N = univ := not_ne_iff.mp hproper
    have hN : N = univ.erase i := by
      ext j
      constructor
      · intro hj
        have hj' := (mem_filter.mp hj).2.1
        exact mem_erase.mpr ⟨hj', mem_univ _⟩
      · intro hj
        obtain ⟨hji, _⟩ := mem_erase.mp hj
        have hmem : j ∈ ({i} : Finset V) ∪ N := by rw [hcover]; exact mem_univ _
        rcases mem_union.mp hmem with hi | hN
        · exact (hji (by simpa using hi)).elim
        · exact hN
    rw [show univ.filter (fun j ↦ j ≠ i ∧ f i j = 0) = N by rfl, hN,
      card_erase_of_mem (mem_univ i), card_univ]
    omega

#print axioms TripleWeights.strict_neighbors
#print axioms TripleWeights.two_zero_neighbors

end
end HalfCuts
