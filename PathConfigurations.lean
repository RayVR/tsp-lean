import LineCuts

/-!
# Path configuration inequalities

Each column i has p i steps and p i + 1 nonempty pieces. The height
of piece j is j divided by the number of steps. The two end sets have
heights zero and one. The end sets can be empty.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- A path configuration with a step count for each column. -/
structure PathConfiguration (B : I → Finset (Finset V)) (p : I → ℕ) (z : V → ℝ) : Prop where
  positive : ∀ i, 1 ≤ p i
  pieces : ∀ i, Separated (B i)
  nonempty : ∀ i, ∀ A ∈ B i, A.Nonempty
  columns : ∀ i j, i ≠ j → Disjoint (covered (B i)) (covered (B j))
  levels : ∀ i, ∃ e : Fin (p i + 1) ≃ ↥(B i),
    ∀ j, ∀ a ∈ (e j).val, z a = (j.val : ℝ) / p i
  ends : ∀ a, (∀ i, a ∉ covered (B i)) → z a = 0 ∨ z a = 1

/-- The dual value for each column is one plus the cost of two steps. -/
def pathBase (p : I → ℕ) : ℝ := ∑ i, (1 + 2 / (p i : ℝ))

/-- The subtour relaxation with all path inequalities for k or more columns. -/
def PathsFeasible (k : ℕ) (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧
    ∀ {J : Type} [Fintype J], 3 ≤ Fintype.card J → Odd (Fintype.card J) → k ≤ Fintype.card J →
    ∀ (B : J → Finset (Finset V)) (p : J → ℕ) (z : V → ℝ),
      PathConfiguration B p z →
      1 + pathBase p ≤ objective (pathPrice B (fun i => 1/(p i : ℝ)) z) x

end
end FractionalCuts
