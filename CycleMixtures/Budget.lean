import DiamondTours
import QuarticWalkCost

/-!
# A distribution on complementary pairs with a repair budget

A budget assigns a capacity to each edge. One distribution must meet
the sum of the capacities on each set of paid edges.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- One finite distribution controls the two component counts
for all sets of free edges at the same time. -/
def PairBudget (g : E → V × V) (b : E → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (X : I → Finset E),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, EvenState g (X i)) ∧
    ∀ D : Finset E, ∑ i, p i * pairExcess g D (X i) ≤ ∑ e ∈ univ \ D, b e

theorem PairBudget.tours [Nontrivial V] {b : E → ℝ}
    (h : PairBudget g b) (r : V) (hj : Joins g univ univ) (he : EvenState g univ) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ ∑ e, (1/2 + b e) * c (g e).1 (g e).2 := by
  obtain ⟨I,_,p,X,hp,ht,hx,hb⟩ := h
  exact excess_tours r hj he hp ht hx hb

theorem PairBudget.uniform_tours [Nontrivial V] {b : ℝ}
    (h : PairBudget g (fun _ => b)) (r : V) (hj : Joins g univ univ) (he : EvenState g univ) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (1 + 2*b) * objective c (graphPoint 4 g) := by
  obtain ⟨A,_,q,l,hp,ht,hl,hcost⟩ := h.tours r hj he
  refine ⟨A,inferInstance,q,l,hp,ht,hl,?_⟩
  intro c cs cz cn ct
  refine (hcost c cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs, ← mul_sum]
  push_cast
  ring

#print axioms PairBudget.uniform_tours

end
end RailBridge.CycleMixture
