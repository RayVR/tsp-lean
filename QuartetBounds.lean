import QuartetSolver
import RankGauge
import RankCounts

namespace TourDecomposition.Quartet
open Finset TreeBalance LocalObstructions FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The inferred tree does not change after a vertex shift. -/
theorem tree_gauge (q : V → V → ℚ) (p : V → ℚ) (S : Finset V) (z : V) :
    tree (fun x y => q x y + p x + p y) S z = tree q S z := by
  have hh : close (fun x y => q x y + p x + p y) = close q := by
    funext a b c d
    unfold close
    rw [wins_gauge]
  have hb (a : V) :
      BuildRooted.build (close (fun x y => q x y + p x + p y) a) (S.erase a) =
        BuildRooted.build (close q a) (S.erase a) := by
    congr 1
    exact congrFun hh a
  simp only [tree,hb]

/-- The algorithm selects the same tour after a vertex shift. This includes ties. -/
theorem solve_gauge (q : V → V → ℚ) (p : V → ℚ) (r : V) :
    solve (fun x y => q x y + p x + p y) r = solve q r := by
  simp only [solve,exceptions_gauge,tree_gauge,rankSolve_add_potentials]

/-- The search first succeeds at the size of the selected deletion set. -/
theorem first_budget (q : V → V → ℚ) :
    let k := (exceptions q).card
    let f := findDeletion (Good q)
    ((List.range k).findSome? f = none) ∧ f k = some (exceptions q) := by
  intro k f
  obtain ⟨hg,hmin⟩ := exceptions_spec q
  have hno : (List.range k).findSome? f = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro i hi
    cases he : f i with
    | none => rfl
    | some D =>
      have hs := findDeletion_sound (good_empty q) (good_local q) he
      exact False.elim (not_le_of_gt (List.mem_range.mp hi) ((hmin D hs.2).trans hs.1))
  have hyes : (f k).isSome = true :=
    (findDeletion_success_iff _ (good_empty q) (good_local q) _).mpr
      ⟨exceptions q,le_rfl,hg⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hyes
  refine ⟨hno,?_⟩
  have hk : k ≤ Fintype.card V := card_le_univ _
  have heq : (List.range (Fintype.card V + 1)).findSome? f = some D := by
    rw [show Fintype.card V + 1 = k + 1 + (Fintype.card V - k) by omega,
      List.range_add,List.range_succ,List.findSome?_append,List.findSome?_append,hno,
      Option.none_or,List.findSome?_cons,hD]
    rfl
  change f k = some (((List.range (Fintype.card V + 1)).findSome? f).getD univ)
  rw [heq,hD]
  rfl

private theorem nodeBound_five (k : ℕ) : 4 * nodeBound 5 k + 1 = 5^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nodeBound,pow_succ,← ih]; ring

/-- The node count includes all budgets through the first success. -/
theorem total_search_bound (q : V → V → ℚ) (k : ℕ) :
    16 * (∑ i ∈ range (k + 1), searchNodes i (badSets (Good q))) +
      4 * (k + 1) + 5 ≤ 5^(k+2) := by
  have he : 16 * (∑ i ∈ range (k + 1), nodeBound 5 i) + 4 * (k + 1) + 5 = 5^(k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [sum_range_succ,pow_succ,← ih]
      have hh := nodeBound_five (k+1)
      rw [show k + 1 + 1 = k + 2 from rfl,← ih] at hh
      omega
  rw [← he]
  have hsum := sum_le_sum (s := range (k+1)) (fun i _ =>
    findDeletion_searchNodes_le (Good q) i)
  omega

/-- Counts for the complete solver at its minimum defect.
The bounds count local sets, search nodes, table entries and candidate joins. -/
theorem solve_bounds (q : V → V → ℚ) (hs : ∀ a b, q a b = q b a) (r : V) :
    let n := Fintype.card V
    let D := exceptions q
    let k := D.card
    let M := 4 * 16^k * (n+1)^2
    let t := tree q Dᶜ r
    let pass := GlobalPorts.pass fun _ => D
    (smallSets (V := V)).card ≤ n^5 ∧
    16 * (∑ i ∈ range (k+1), searchNodes i (badSets (Good q))) +
        4 * (k+1) + 5 ≤ 5^(k+2) ∧
    (∀ s, (rankRunTable q r pass s).card ≤ M) ∧
    rankCandidateCount q r pass t ≤ n * (n+1)^2 + (n-1) * M^2 := by
  intro n D k M t pass
  obtain ⟨ht,hu,_⟩ := (recover q hs r).1
  exact ⟨smallSets_card_le,total_search_bound q k,
    GlobalPorts.rankRunTable_global_card D le_rfl q r,
    rankCandidateCount_global_le t ht hu D le_rfl q r⟩

#print axioms tree_gauge
#print axioms solve_gauge
#print axioms first_budget
#print axioms total_search_bound
#print axioms solve_bounds
end TourDecomposition.Quartet
