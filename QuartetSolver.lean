import QuartetTree
import LocalObstructions

namespace TourDecomposition.Quartet
open Finset TreeBalance TSPRealTours LocalObstructions FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- For symmetric costs the search succeeds if and only if a strict binary tree has at most `k` dirty cities. -/
theorem recognition_iff (q : V → V → ℚ) (hs : ∀ a b, q a b = q b a) (r : V) (k : ℕ) :
    (findDeletion (Good q) k).isSome = true ↔
      ∃ D : Finset V, D.card ≤ k ∧ ∃ t : BinTree V, t.DisjointSubtrees ∧
        t.leaves = univ ∧ ∀ A ∈ t.sides, StrictOn q Dᶜ A := by
  rw [findDeletion_success_iff _ (good_empty q) (good_local q)]
  exact exists_congr fun D => and_congr_right fun _ =>
    (good_local q Dᶜ).trans (tree_iff hs Dᶜ r).symm

/-- A minimum set of dirty cities for the strict quartet tests. -/
def exceptions (q : V → V → ℚ) : Finset V :=
  minimumDeletion (Good q)

theorem exceptions_spec (q : V → V → ℚ) :
    Good q (exceptions q)ᶜ ∧ ∀ D : Finset V, Good q Dᶜ → (exceptions q).card ≤ D.card :=
  minimumDeletion_spec (Good q) (good_empty q) (good_local q)

/-- Vertex potentials do not change the selected set of dirty cities. -/
theorem exceptions_gauge (q : V → V → ℚ) (p : V → ℚ) :
    exceptions (fun x y => q x y + p x + p y) = exceptions q :=
  minimumDeletion_congr fun S => iff_of_eq (congrFun (good_gauge q p) S)

/-- The search gives a full tree and a minimum set of dirty vertices. -/
theorem recover (q : V → V → ℚ) (hs : ∀ a b, q a b = q b a) (r : V) :
    let D := exceptions q
    let t := tree q Dᶜ r
    (t.DisjointSubtrees ∧ t.leaves = univ ∧ ∀ A ∈ t.sides, StrictOn q Dᶜ A) ∧
    ∀ (E : Finset V) (u : BinTree V), u.DisjointSubtrees → u.leaves = univ →
      (∀ A ∈ u.sides, StrictOn q Eᶜ A) → D.card ≤ E.card := by
  obtain ⟨hg,hmin⟩ := exceptions_spec q
  exact ⟨hg.tree_spec hs r,fun E _ ht hu hstr => hmin E (good_of_tree hs ht hu hstr)⟩

/-- Solve a symmetric rational instance from the costs and the tour anchor alone. -/
def solve (q : V → V → ℚ) (r : V) : List V :=
  let D := exceptions q
  rankSolve q r (GlobalPorts.pass fun _ => D) (tree q Dᶜ r)

/-- The inferred tree and the exceptions suffice for global optimality. -/
theorem solve_exact (q : V → V → ℚ) (hs : ∀ a b, q a b = q b a) (r : V) :
    let c := fun u v => (q u v : ℝ)
    IsTour r (solve q r) ∧
      ∀ l, IsTour r l → pathCost c r (solve q r) r ≤ pathCost c r l r := by
  obtain ⟨ht,hu,hstrict⟩ := (recover q hs r).1
  exact GlobalPorts.rankSolve_global_exact _ ht hu (exceptions q) q r hs
    (strictSides_to_globalWeak rfl hstrict)

#print axioms recognition_iff
#print axioms exceptions_spec
#print axioms exceptions_gauge
#print axioms recover
#print axioms solve_exact
end TourDecomposition.Quartet
