import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel

/-!
# Incidence graph of the projective plane on 26 vertices

The `(13, 4, 1)` difference set `{0, 1, 3, 9}` in `Fin 13` gives a simple bipartite graph on `Bool × Fin 13`.
Points have label `false`, and lines have label `true`.
A point `p` and a line `l` are adjacent when `l - p` is in `{0, 1, 3, 9}`.
This graph has 26 vertices, degree 4 at each vertex, a bipartition, and no 4-cycle.
-/

namespace CutParityLaw

open Finset

/-- The cyclic difference set `{0, 1, 3, 9}` in `Fin 13`. -/
def diffSet : Finset (Fin 13) := {0, 1, 3, 9}

/-- Adjacency from points (`false`) to lines (`true`) by `diffSet`. -/
def planeFourAdj : Bool × Fin 13 → Bool × Fin 13 → Prop
  | (false, p), (true, l) => l - p ∈ diffSet
  | (true, l), (false, p) => l - p ∈ diffSet
  | _, _ => False

/-- The 26-vertex simple bipartite graph on `Bool × Fin 13`. -/
def planeFourGraph : SimpleGraph (Bool × Fin 13) where
  Adj := planeFourAdj
  symm := by
    rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ h <;> exact h
  loopless := by
    rintro ⟨_ | _, _⟩ h <;> exact h

instance : DecidableRel planeFourGraph.Adj := fun u v => by
  rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩ <;>
    dsimp [planeFourGraph, planeFourAdj] <;> infer_instance

private lemma diffSet_card : diffSet.card = 4 := by
  decide

private lemma neighborFinset_point (p : Fin 13) :
    planeFourGraph.neighborFinset (false, p) = diffSet.image fun d => (true, p + d) := by
  ext ⟨b, l⟩
  cases b
  · simp [planeFourGraph, planeFourAdj]
  · simp only [SimpleGraph.mem_neighborFinset, planeFourGraph, planeFourAdj,
      mem_image, Prod.mk.injEq, true_and]
    constructor
    · intro h
      exact ⟨l - p, h, by abel⟩
    · rintro ⟨d, hd, rfl⟩
      simpa using hd

private lemma neighborFinset_line (l : Fin 13) :
    planeFourGraph.neighborFinset (true, l) = diffSet.image fun d => (false, l - d) := by
  ext ⟨b, p⟩
  cases b
  · simp only [SimpleGraph.mem_neighborFinset, planeFourGraph, planeFourAdj,
      mem_image, Prod.mk.injEq, true_and]
    constructor
    · intro h
      exact ⟨l - p, h, by abel⟩
    · rintro ⟨d, hd, rfl⟩
      simpa using hd
  · simp [planeFourGraph, planeFourAdj]

/-- The vertex type `Bool × Fin 13` has 26 elements. -/
theorem planeFourGraph_card : Fintype.card (Bool × Fin 13) = 26 := by
  simp

/-- Each vertex of `planeFourGraph` has degree 4. -/
theorem planeFourGraph_isRegularOfDegree : planeFourGraph.IsRegularOfDegree 4 := by
  rintro ⟨b, x⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases b
  · rw [neighborFinset_point, card_image_of_injective _ (fun d₁ d₂ h =>
      add_left_cancel (Prod.mk.inj h).2), diffSet_card]
  · rw [neighborFinset_line, card_image_of_injective _ (fun d₁ d₂ h =>
      sub_right_inj.mp (Prod.mk.inj h).2), diffSet_card]

/-- The map `Prod.fst` gives a bipartition of `planeFourGraph`. -/
theorem planeFourGraph_bipartite :
    ∃ col : Bool × Fin 13 → Bool, ∀ u v, planeFourGraph.Adj u v → col u ≠ col v := by
  refine ⟨Prod.fst, ?_⟩
  rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ h <;> simp [planeFourGraph, planeFourAdj] at h ⊢

private def firstOfDiff (d : Fin 13) : Fin 13 :=
  if d = 1 ∨ d = 5 ∨ d = 11 then 1
  else if d = 2 ∨ d = 3 ∨ d = 7 then 3
  else if d = 6 ∨ d = 8 ∨ d = 9 then 9
  else 0

private lemma firstOfDiff_sub {x y : Fin 13}
    (hx : x ∈ diffSet) (hy : y ∈ diffSet) (hne : x ≠ y) :
    firstOfDiff (x - y) = x := by
  simp only [diffSet, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl
  all_goals first | exact (hne rfl).elim | decide

private lemma diffSet_sub_unique {x₁ x₂ y₁ y₂ : Fin 13}
    (hx₁ : x₁ ∈ diffSet) (hx₂ : x₂ ∈ diffSet)
    (hy₁ : y₁ ∈ diffSet) (hy₂ : y₂ ∈ diffSet)
    (heq : x₁ - x₂ = y₁ - y₂) :
    x₁ = x₂ ∨ x₁ = y₁ := by
  by_cases h12 : x₁ = x₂
  · exact Or.inl h12
  · right
    have hy12 : y₁ ≠ y₂ := by
      intro hy
      subst hy
      rw [sub_self, sub_eq_zero] at heq
      exact h12 heq
    have h₁ := firstOfDiff_sub hx₁ hx₂ h12
    have h₂ := firstOfDiff_sub hy₁ hy₂ hy12
    rw [← h₁, heq, h₂]

private lemma no_square_from_point {p₁ l₁ p₂ l₂ : Fin 13}
    (hab : planeFourGraph.Adj (false, p₁) (true, l₁))
    (hbc : planeFourGraph.Adj (true, l₁) (false, p₂))
    (hcd : planeFourGraph.Adj (false, p₂) (true, l₂))
    (hda : planeFourGraph.Adj (true, l₂) (false, p₁))
    (hp : p₁ ≠ p₂) (hl : l₁ ≠ l₂) : False := by
  have heq : (l₁ - p₁) - (l₁ - p₂) = (l₂ - p₁) - (l₂ - p₂) := by abel
  rcases diffSet_sub_unique hab hbc hda hcd heq with h | h
  · exact hp (sub_right_inj.mp h)
  · exact hl (sub_left_inj.mp h)

/-- The graph `planeFourGraph` has no 4-cycle. -/
theorem planeFourGraph_no_square :
    ∀ a b c d, planeFourGraph.Adj a b → planeFourGraph.Adj b c →
      planeFourGraph.Adj c d → planeFourGraph.Adj d a →
      a ≠ c → b ≠ d → False := by
  rintro ⟨ba, xa⟩ ⟨bb, xb⟩ ⟨bc, xc⟩ ⟨bd, xd⟩ hab hbc hcd hda hac hbd
  cases ba <;> cases bb <;> cases bc <;> cases bd
  all_goals first
    | exact hab
    | exact hbc
    | exact hcd
    | exact hda
    | exact no_square_from_point hab hbc hcd hda
        (fun h => hac (by rw [h])) (fun h => hbd (by rw [h]))
    | exact no_square_from_point hbc hcd hda hab
        (fun h => hbd (by rw [h])) (fun h => hac (by rw [h]))

/-- The graph `planeFourGraph` has 26 vertices, degree 4, a bipartition, and no 4-cycle. -/
theorem planeFourGraph_witness :
    Fintype.card (Bool × Fin 13) = 26 ∧
    planeFourGraph.IsRegularOfDegree 4 ∧
    (∃ col : Bool × Fin 13 → Bool, ∀ u v, planeFourGraph.Adj u v → col u ≠ col v) ∧
    (∀ a b c d, planeFourGraph.Adj a b → planeFourGraph.Adj b c →
      planeFourGraph.Adj c d → planeFourGraph.Adj d a →
      a ≠ c → b ≠ d → False) :=
  ⟨planeFourGraph_card, planeFourGraph_isRegularOfDegree,
    planeFourGraph_bipartite, planeFourGraph_no_square⟩

#print axioms planeFourGraph_card
#print axioms planeFourGraph_isRegularOfDegree
#print axioms planeFourGraph_bipartite
#print axioms planeFourGraph_no_square
#print axioms planeFourGraph_witness

end CutParityLaw
