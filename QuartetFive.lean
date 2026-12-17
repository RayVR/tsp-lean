import QuartetSolver

namespace TourDecomposition.QuartetFive

open Finset TourDecomposition.Quartet

/-- The distance is one on the five-cycle and two on its other distinct pairs. -/
def q (i j : Fin 5) : ℚ :=
  if i = j then 0
  else if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 1
  else 2

theorem q_self (i : Fin 5) : q i i = 0 := by
  simp [q]

theorem q_symm (i j : Fin 5) : q i j = q j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · rw [q, q, if_neg hij, if_neg (Ne.symm hij)]
    congr 1
    exact propext or_comm

theorem q_nonneg (i j : Fin 5) : 0 ≤ q i j := by
  by_cases hij : i = j
  · simp [q, hij]
  · by_cases hcycle : (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
    · simp [q, hij, hcycle]
    · simp [q, hij, hcycle]

theorem q_pos {i j : Fin 5} (hij : i ≠ j) : 0 < q i j := by
  unfold q
  rw [if_neg hij]
  split <;> norm_num

theorem q_triangle : ∀ i j k : Fin 5, q i k ≤ q i j + q j k := by
  decide +kernel

/-- Each set with at most four vertices satisfies all quartet tests. -/
theorem good_of_card_le_four (S : Finset (Fin 5)) (hS : S.card ≤ 4) : Good q S := by
  revert S
  decide +kernel

/-- The complete five-cycle fails one five-vertex quartet law. -/
theorem not_good_univ : ¬ Good q (univ : Finset (Fin 5)) := by
  decide +kernel

/-- One vertex suffices, independent of its position. -/
theorem good_compl_singleton (v : Fin 5) : Good q ({v}ᶜ : Finset (Fin 5)) := by
  apply good_of_card_le_four
  rw [card_compl, card_singleton]
  norm_num

/-- The remaining cities satisfy the tests if and only if the deletion set is nonempty. -/
theorem good_compl_iff_nonempty (D : Finset (Fin 5)) : Good q Dᶜ ↔ D.Nonempty := by
  constructor
  · intro hgood
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    subst D
    exact not_good_univ (by simpa using hgood)
  · intro hD
    apply good_of_card_le_four
    rw [card_compl]
    change 5 - D.card ≤ 4
    have hcard : 1 ≤ D.card := card_pos.mpr hD
    omega

private theorem card_eq_one {V : Type*} [LinearOrder V] [Fintype V]
    (c : V → V → ℚ) (v : V) (h : ∀ D : Finset V, Good c Dᶜ ↔ D.Nonempty) :
    (exceptions c).card = 1 := by
  obtain ⟨hg,hmin⟩ := exceptions_spec c
  have hl := card_pos.mpr ((h _).mp hg)
  have hu := hmin {v} ((h _).mpr (singleton_nonempty v))
  exact Nat.le_antisymm (hu.trans_eq (card_singleton _)) hl

/-- The minimum defect is one, although no four cities show a failure. -/
theorem defect_one : (exceptions q).card = 1 := by
  have hdec : instDecidableEqFin 5 =
      (fun a b => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have h := good_compl_iff_nonempty
  rw [hdec] at h
  exact card_eq_one q 0 h

theorem no_strict_tree :
    ¬ ∃ t : TreeBalance.BinTree (Fin 5), t.DisjointSubtrees ∧ t.leaves = univ ∧
      ∀ A ∈ t.sides, StrictOn q univ A := by
  rintro ⟨_,ht,hu,hs⟩
  exact not_good_univ (good_of_tree q_symm ht hu hs)

#print axioms defect_one
#print axioms no_strict_tree
#print axioms q_symm
#print axioms q_triangle
#print axioms good_of_card_le_four
#print axioms not_good_univ
#print axioms good_compl_singleton
#print axioms good_compl_iff_nonempty

end TourDecomposition.QuartetFive
