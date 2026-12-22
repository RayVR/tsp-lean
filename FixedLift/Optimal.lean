import PairCutReduction

/-!
# LP optimality for a metric projection

A surjection permits contraction to a feasible point with no increase in metric cost.
-/

namespace PairMeanCost

open Finset FractionalCuts
open scoped BigOperators

noncomputable section

/-- Contraction preserves the pullback objective when the base cost has zero diagonal. -/
theorem objective_contract
    {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (pi : U → V) (c : V → V → ℝ) (z : U → U → ℝ)
    (hdiag : ∀ v, c v v = 0) :
    objective c (contract pi z) = objective (fun u w ↦ c (pi u) (pi w)) z := by
  unfold objective
  congr 1
  calc
    ∑ i : V, ∑ j : V, c i j * contract pi z i j =
        ∑ i : V, ∑ j : V,
          ∑ u ∈ univ.filter (fun u ↦ pi u = i),
            ∑ w ∈ univ.filter (fun w ↦ pi w = j), c i j * z u w := by
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst j
        simp [contract, hdiag]
      · simp only [contract, hij, ↓reduceIte, mul_sum]
    _ = ∑ i : V, ∑ u ∈ univ.filter (fun u ↦ pi u = i),
          ∑ j : V, ∑ w ∈ univ.filter (fun w ↦ pi w = j),
            c (pi u) (pi w) * z u w := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun u hu ↦ ?_
      have hpi : pi u = i := (mem_filter.mp hu).2
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun w hw ↦ ?_
      have hpw : pi w = j := (mem_filter.mp hw).2
      rw [hpi, hpw]
    _ = ∑ i : V, ∑ u ∈ univ.filter (fun u ↦ pi u = i),
          ∑ w : U, c (pi u) (pi w) * z u w := by
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ ?_
      simpa using (sum_fiberwise_eq_sum_filter univ univ pi
        (fun w ↦ c (pi u) (pi w) * z u w))
    _ = ∑ u : U, ∑ w : U, c (pi u) (pi w) * z u w := by
      simpa using (sum_fiberwise_eq_sum_filter univ univ pi
        (fun u ↦ ∑ w : U, c (pi u) (pi w) * z u w))

/-- An objective-preserving feasible lift of an LP optimum is an LP optimum. -/
theorem lp_optimum_of_surjective_lift
    {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Nontrivial V]
    {pi : U → V} (hpi : Function.Surjective pi)
    {c x : V → V → ℝ} {y : U → U → ℝ}
    (hcsym : ∀ i j, c i j = c j i) (hcdiag : ∀ i, c i i = 0)
    (hctri : ∀ i j k, c i k ≤ c i j + c j k)
    (hx : IsLPOptimum c x) (hy : SubtourFeasible y)
    (hobj : objective (fun u w ↦ c (pi u) (pi w)) y = objective c x) :
    IsLPOptimum (fun u w ↦ c (pi u) (pi w)) y := by
  refine ⟨hy, fun z hz ↦ ?_⟩
  obtain ⟨z', hz', _, hcost⟩ :=
    exists_contracted_of_surjective hpi hz.symm hz.nonneg hz.subtour
  calc
    objective (fun u w ↦ c (pi u) (pi w)) y = objective c x := hobj
    _ ≤ objective c z' := hx.2 z' hz'
    _ ≤ objective c (contract pi z) := hcost c hcsym hctri
    _ = objective (fun u w ↦ c (pi u) (pi w)) z := objective_contract pi c z hcdiag

#print axioms objective_contract
#print axioms lp_optimum_of_surjective_lift

end

end PairMeanCost
