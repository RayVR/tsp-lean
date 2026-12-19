import ArcSpanning

/-!
# Tours from a list of omitted arcs

A side must occur in the omitted arcs of one third of the walks.
The same walks give the cost bound for all symmetric metrics.
-/

namespace PortArcs

open Finset FundamentalMatch FractionalCuts RailBridge.Subdivision

private lemma sum_keep {V : Type} {k : ℕ} (s : Fin (3 * k) → V → Bool)
    (hf : ∀ i, (univ.filter fun j => s j i = true).card = k) (i : V) :
    ∑ j : Fin (3 * k), (if s j i = true then 0 else 1) = 2 * k := by
  have hpt (j : Fin (3 * k)) :
      (if s j i = true then 0 else 1) + (if s j i = true then 1 else 0) = 1 := by
    cases s j i <;> rfl
  have hsum :
      ∑ j : Fin (3 * k),
        ((if s j i = true then 0 else 1) + (if s j i = true then 1 else 0)) =
      ∑ _j : Fin (3 * k), 1 :=
    sum_congr rfl fun j _ => hpt j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← card_filter, hf] at hsum
  omega

private lemma sum_copies {V : Type} [DecidableEq V] {R : Equiv.Perm V}
    {M : V → V} {B : Finset V} {k : ℕ} (s : Fin (3 * k) → V → Bool)
    (h : ∀ j, Omission R M B (s j))
    (hf : ∀ i, (univ.filter fun j => s j i = true).card = k) (i : V) :
    ∑ j : Fin (3 * k), copies R M B (s j) i = 4 * k := by
  by_cases hi : i ∈ B
  · have hpt (j : Fin (3 * k)) :
        copies R M B (s j) i + (if s j i = true then 1 else 0) +
          (if s j (R.symm i) = true then 1 else 0) = 2 := by
      rcases (h j).marked i hi with hm | hm
      · cases hs : s j i <;> simp [copies, hi, hm, hs]
      · cases hr : s j (R.symm i) <;> simp [copies, hi, hm, hr]
    have hsum :
        ∑ j : Fin (3 * k),
          (copies R M B (s j) i + (if s j i = true then 1 else 0) +
            (if s j (R.symm i) = true then 1 else 0)) =
        ∑ _j : Fin (3 * k), 2 :=
      sum_congr rfl fun j _ => hpt j
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← card_filter, hf] at hsum
    omega
  · have hpt (j : Fin (3 * k)) :
        copies R M B (s j) i =
          2 * (if s j i = true then 1 else 0) + 2 * (if s j (M i) = true then 1 else 0) := by
      rcases ((h j).other i hi).2 with ho | ho
      · cases hM : s j (M i) <;> simp [copies, hi, ho, hM]
      · cases hs : s j i <;> simp [copies, hi, ho, hs]
    have hsum :
        ∑ j : Fin (3 * k), copies R M B (s j) i =
        ∑ j : Fin (3 * k),
          (2 * (if s j i = true then 1 else 0) + 2 * (if s j (M i) = true then 1 else 0)) :=
      sum_congr rfl fun j _ => hpt j
    rw [hsum]
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, hf]
    omega

/-- The sum of the walks is equal to `4 * k` times the table for weight `1 / 2`. -/
theorem walk_exact {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm V}
    {M : V → V} {B : Finset V} {k : ℕ} (s : Fin (3*k) → V → Bool)
    (h : ∀ j, Omission R M B (s j))
    (hf : ∀ i, (univ.filter fun j => s j i = true).card = k)
    (p q : V) :
    ((∑ j, walk R M B (s j) p q : ℕ) : ℝ) = 4 * k * FundamentalMatch.table M R R.symm (1/2) p q := by
  have hnat : ∑ j, walk R M B (s j) p q =
      (if q = M p then 4 * k else 0) +
      (if q = R p then 2 * k else 0) +
      (if q = R.symm p then 2 * k else 0) := by
    unfold walk
    simp only [sum_add_distrib]
    congr 1
    · congr 1
      · by_cases hM : q = M p <;> simp [hM, sum_copies s h hf p]
      · by_cases hR : q = R p <;> simp [hR, sum_keep s hf p]
    · by_cases hRs : q = R.symm p <;> simp [hRs, sum_keep s hf (R.symm p)]
  rw [hnat]
  unfold FundamentalMatch.table
  simp only [Nat.cast_add, mul_add, mul_ite, mul_zero]
  congr 1
  · congr 1
    · split_ifs <;> push_cast <;> ring
    · split_ifs <;> push_cast <;> ring
  · split_ifs <;> push_cast <;> ring

#print axioms walk_exact

variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm V}
    {M : V → V} {B : Finset V}

/-- Each omission gives a connected even spanning multigraph. -/
theorem Omission.crossings {s : V → Bool} (h : Omission R M B s)
    (hR : ∀ i, R i ≠ i) (hM : IsMatching M) (hB : Core R M B)
    (g : V → Bool) (hg : PathSubtour.Nonconstant g) :
    2 ≤ railCut (walk R M B s) g ∧ Even (railCut (walk R M B s) g) := by
  apply SquareAxes.cut_count _ (h.symm hM hB) (walk_diag R hR hM B s) h.even g
  by_contra! he
  obtain ⟨u,v,hne⟩ := hg
  exact hne (h.connected hB g he u v)

/-- A balanced list of omissions gives a feasible point and a common list of tours. -/
theorem arc_tours {k : ℕ} (hk : 0 < k) (hR : ∀ i, R i ≠ i) (hM : IsMatching M) (hB : Core R M B)
    (s : Fin (3*k) → V → Bool) (h : ∀ j, Omission R M B (s j))
    (hf : ∀ i, (univ.filter fun j => s j i = true).card = k)
    (hn : 3 ≤ Fintype.card V) (r : V) :
    SubtourFeasible (table M R R.symm (1/2)) ∧
      WalkBudget (table M R R.symm (1/2)) k ∧ EqualTours r (table M R R.symm (1/2)) k := by
  have hw : WalkBudget (table M R R.symm (1/2)) k :=
    ⟨fun j => walk R M B (s j), fun j => (h j).symm hM hB,
      fun j => (h j).crossings hR hM hB, fun p q => (walk_exact s h hf p q).le⟩
  have hrev (i : V) : R.symm i ≠ i := fun he =>
    hR i ((R.symm_apply_eq.mp he).symm)
  refine ⟨ChordLift.feasible_of_walks (half_symm R hM) (table_diag _ hM.2 hR hrev)
    (table_row_sum _ _ _ _) (half_entries _ _) ?_ ?_ hw, hw, hw.equalTours hn r hk⟩
  · positivity
  push_cast
  linarith [(Nat.cast_pos (α := ℝ)).mpr hk]

#print axioms Omission.crossings
#print axioms arc_tours

end PortArcs
