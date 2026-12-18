import CheckedWitness
import CertifiedSolver

namespace CheckedWitness
open TreeBalance TourDecomposition TSPRealTours SelectedCutTours

variable {n : ℕ} (q : Fin n → Fin n → ℚ) (T : BinTree (Fin n))
    (D : Finset (Fin n) → Finset (Fin n)) (p : Finset (Fin n) → Fin n → ℚ) (k : ℕ)

/-- The tree gives the cuts. The input table gives all costs. -/
def checkHierarchy : Bool :=
  distinctLeaves T && decide (T.leaves = Finset.univ) &&
    decide (T.sides.filter (fun P => (D P).card ≤ k ∧
      checkTwoMin ⟨q, fun i => decide (i ∈ P), fun i => decide (i ∈ D P), some (p P), none⟩ =
        true) = T.sides)

private theorem side_valid (h : checkHierarchy q T D p k = true)
    {P : Finset (Fin n)} (hP : P ∈ T.sides) :
    (D P).card ≤ k ∧ ValidCut
      ⟨q, fun i => decide (i ∈ P), fun i => decide (i ∈ D P), some (p P), none⟩ := by
  simp only [checkHierarchy, Bool.and_eq_true, decide_eq_true_eq, Finset.filter_eq_self] at h
  exact ⟨(h.2 P hP).1, checkTwoMin_sound _ (h.2 P hP).2⟩

/-- Each optimum satisfies the bound on each side of the tree. -/
theorem hierarchy_preserves (h : checkHierarchy q T D p k = true)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost (realCost q) r l r ≤ pathCost (realCost q) r l' r)
    {P : Finset (Fin n)} (hP : P ∈ T.sides) :
    crossing (fun i => decide (i ∈ P)) r l r ≤ 2*k + 2 := by
  obtain ⟨hk, hv⟩ := side_valid q T D p k h hP
  have hc := crossing_bound_of_valid _ hv r l ht ho
  have he : dirtySet (fun i => decide (i ∈ D P)) = D P := by ext; simp [dirtySet]
  dsimp only at hc
  rw [he] at hc
  omega

/-- The solver returns an optimal tour for each accepted hierarchy. -/
theorem hierarchy_solves (h : checkHierarchy q T D p k = true) (r : Fin n) :
    ∃ s, solveChecked T D k q r = some s ∧ IsTour r s ∧
      ∀ l, IsTour r l → pathCost (realCost q) r s r ≤ pathCost (realCost q) r l r := by
  have ha : accepts T D k q = true := by
    apply (accepts_iff ..).mpr
    have he : (fun a b : Fin n => LinearOrder.toDecidableEq a b) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    have hv := fun {P : Finset (Fin n)} (hP : P ∈ T.sides) => side_valid q T D p k h hP
    simp only [checkHierarchy, Bool.and_eq_true, decide_eq_true_eq, distinctLeaves_iff] at h
    rw [he] at h ⊢
    have hm : T.leaves ∈ T.sides := Finset.mem_union_left _ T.leaves_mem_subtrees
    refine ⟨h.1.1, h.1.2, (hv hm).2.1, fun _ hP => (hv hP).1, ?_⟩
    intro P hP u v x y hu hx hV hy du dv dx dy hux hvy
    exact le_of_lt ((hv hP).2.2 u v x y (by simp [hu]) (by simp [hx])
      (by simp [hV]) (by simp [hy]) (by simp [du]) (by simp [dv])
      (by simp [dx]) (by simp [dy]) hux hvy)
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((solveChecked_isSome T D k q r).trans ha)
  exact ⟨s, hs, solveChecked_sound hs⟩

#print axioms hierarchy_preserves
#print axioms hierarchy_solves

end CheckedWitness

namespace HierarchyTest
open CheckedWitness TreeBalance TourDecomposition

def tree : BinTree (Fin 4) := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

#guard checkHierarchy exClean.cost tree (fun _ => ∅) (fun _ _ => 0) 0
#guard (solveChecked tree (fun _ => ∅) 0 exClean.cost 0).isSome
#guard !checkHierarchy exTie.cost tree (fun _ => ∅) (fun _ _ => 0) 0
#guard !checkHierarchy exClean.cost (.node tree (.leaf 0)) (fun _ => ∅) (fun _ _ => 0) 0
#guard !checkHierarchy exClean.cost tree (fun _ => {1}) (fun _ _ => 0) 0

end HierarchyTest
