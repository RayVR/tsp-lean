import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# The triple-city metric

The construction replaces each directed vertex with a path of three vertices.
-/

namespace TripleMetric

abbrev City (V : Type*) := V × Fin 3

/-- Two cities follow each other on one triple path. -/
def internal {V : Type*} (x y : City V) : Prop :=
  x.1 = y.1 ∧
    ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0) ∨
      (x.2 = 1 ∧ y.2 = 2) ∨ (x.2 = 2 ∧ y.2 = 1))

/-- A directed arc joins the last port to the first port. -/
def directed {V : Type*} (A : V → V → Prop) (x y : City V) : Prop :=
  x.2 = 2 ∧ y.2 = 0 ∧ A x.1 y.1

/-- Unit edges include path edges and the two orientations of directed arcs. -/
def unit {V : Type*} (A : V → V → Prop) (x y : City V) : Prop :=
  internal x y ∨ directed A x y ∨ directed A y x

theorem internal_symm {V : Type*} {x y : City V} : internal x y ↔ internal y x := by
  constructor <;> rintro ⟨h, h01 | h10 | h12 | h21⟩ <;>
    refine ⟨h.symm, ?_⟩ <;> aesop

theorem unit_symm {V : Type*} {A : V → V → Prop} {x y : City V} :
    unit A x y ↔ unit A y x := by
  simp only [unit, internal_symm]
  tauto

/-- The symmetric triple-city cost has values zero, one, and two. -/
noncomputable def cost {V : Type*} (A : V → V → Prop) (x y : City V) : ℝ :=
  by
    classical
    exact if x = y then 0 else if unit A x y then 1 else 2

theorem cost_diag {V : Type*} (A : V → V → Prop) (x : City V) : cost A x x = 0 := by
  classical
  simp [cost]

theorem cost_symm {V : Type*} (A : V → V → Prop) (x y : City V) :
    cost A x y = cost A y x := by
  classical
  by_cases hxy : x = y
  · simp [hxy, cost]
  · simp only [cost, hxy, Ne.symm hxy, if_false]
    rw [unit_symm]

theorem cost_nonneg {V : Type*} (A : V → V → Prop) (x y : City V) :
    0 ≤ cost A x y := by
  classical
  simp only [cost]
  split_ifs <;> norm_num

theorem cost_pos {V : Type*} (A : V → V → Prop) {x y : City V} (hxy : x ≠ y) :
    1 ≤ cost A x y := by
  classical
  simp only [cost, hxy, if_false]
  split_ifs <;> norm_num

theorem cost_le_two {V : Type*} (A : V → V → Prop) (x y : City V) :
    cost A x y ≤ 2 := by
  classical
  simp only [cost]
  split_ifs <;> norm_num

theorem cost_eq_one_iff {V : Type*} (A : V → V → Prop) {x y : City V} :
    cost A x y = 1 ↔ x ≠ y ∧ unit A x y := by
  classical
  simp only [cost]
  by_cases hxy : x = y <;> by_cases hu : unit A x y <;> simp [hxy, hu]

theorem cost_eq_two_iff {V : Type*} (A : V → V → Prop) {x y : City V} :
    cost A x y = 2 ↔ x ≠ y ∧ ¬ unit A x y := by
  classical
  simp only [cost]
  by_cases hxy : x = y <;> by_cases hu : unit A x y <;> simp [hxy, hu]

theorem cost_triangle {V : Type*} (A : V → V → Prop) (x y z : City V) :
    cost A x z ≤ cost A x y + cost A y z := by
  by_cases hxy : x = y
  · subst y
    simp [cost_diag]
  by_cases hyz : y = z
  · subst z
    simp [cost_diag]
  calc
    cost A x z ≤ 2 := cost_le_two A x z
    _ ≤ cost A x y + cost A y z := by
      linarith [cost_pos A hxy, cost_pos A hyz]

/-- The triple-city cost is a symmetric metric. -/
theorem metric {V : Type*} (A : V → V → Prop) :
    (∀ x, cost A x x = 0) ∧ (∀ x y, 0 ≤ cost A x y) ∧
      (∀ x y, cost A x y = cost A y x) ∧
      ∀ x y z, cost A x z ≤ cost A x y + cost A y z :=
  ⟨cost_diag A, cost_nonneg A, cost_symm A, cost_triangle A⟩

end TripleMetric

#print axioms TripleMetric.metric
