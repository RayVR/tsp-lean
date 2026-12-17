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
  exact ⟨smallSets_card_le,total_search_bound (Good q) k,
    GlobalPorts.rankRunTable_global_card D le_rfl q r,
    rankCandidateCount_global_le t ht hu D le_rfl q r⟩

#print axioms tree_gauge
#print axioms solve_gauge
#print axioms solve_bounds
end TourDecomposition.Quartet
