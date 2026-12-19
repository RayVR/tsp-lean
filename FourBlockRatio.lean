import DegreeRatio
import SmallDegreeConnector

/-!
# Four thirds with binary and complete blocks

No bound on the number of cities is necessary.
Each tight quotient has a maximum of four children and one root.
-/
namespace CutParityLaw

open Finset RailBridge FractionalCuts TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x : V → V → ℝ}

theorem Obstruction.five_children {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (h : Obstruction u e) : 5 ≤ Fintype.card I := by
  classical
  by_contra! h'
  have hl : Fintype.card I ≤ 4 := by omega
  exact h.failure (Equiv.refl _) (small_degree_connector h.size hl h.incidence h.regular h.strict)

/-- A four-child limit on tight quotients gives the bound for arbitrary order. -/
theorem four_children_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hb : ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P → P.parts.card ≤ 4)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  apply half_integral_ratio hx hh _ r c hsym hz ht
  intro T P hp B inst u e h
  have h₅ := h.five_children
  rw [Fintype.card_coe] at h₅
  exact (not_le_of_gt h₅) (hb P hp)

#print axioms Obstruction.five_children
#print axioms four_children_ratio

end
end CutParityLaw
