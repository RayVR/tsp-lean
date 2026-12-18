import PetersenObstruction
import GraphTours

/-!
# Five unit rails

The subtour point has two half-weight five-cycles and five unit rails.
For the step-two order, its support is the Petersen graph.
-/

namespace FiveRails

open Finset FractionalCuts TSPRealTours

noncomputable section

abbrev City := Petersen.City

def rail (i j : City) : Bool :=
  decide ((i.val < 5 ∧ j.val = i.val + 5) ∨ (j.val < 5 ∧ i.val = j.val + 5))

def units (i j : City) : ℕ :=
  if rail i j then 2 else if Petersen.adj i j then 1 else 0

def point (i j : City) : ℝ := units i j / 2

private def crossingUnits (S : Finset City) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, units u v

private theorem units_symm : ∀ i j, units i j = units j i := by
  decide +kernel

private theorem units_loopless : ∀ i, units i i = 0 := by
  decide +kernel

private theorem rail_adj : ∀ i j, rail i j = true → Petersen.adj i j = true := by
  decide +kernel

private theorem crossingUnits_four :
    ∀ S : Finset City, S.Nonempty → S ≠ univ → 4 ≤ crossingUnits S := by
  decide +kernel

private theorem crossingUnits_singleton : ∀ i : City, crossingUnits {i} = 4 := by
  decide +kernel

private theorem cutWeight_eq (S : Finset City) :
    cutWeight point S = (crossingUnits S : ℝ) / 2 := by
  unfold cutWeight crossWeight point crossingUnits
  push_cast
  simp_rw [sum_div]

private theorem point_degree (i : City) : degree point i = 2 := by
  rw [degree, cutWeight_eq, crossingUnits_singleton]
  norm_num

theorem feasible : SubtourFeasible point := by
  refine ⟨?_, ?_, ?_, point_degree, ?_⟩
  · intro i j
    simp [point, units_symm]
  · intro i
    simp [point, units_loopless]
  · intro i j
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro S hS hproper
    rw [cutWeight_eq]
    have h := crossingUnits_four S hS hproper
    have hr : (4 : ℝ) ≤ crossingUnits S := by exact_mod_cast h
    linarith

theorem point_cost : objective (GraphTours.edgePrice Petersen.adj) point = 10 := by
  have he (u v : City) : GraphTours.edgePrice Petersen.adj u v * point u v = point u v := by
    by_cases huv : u = v
    · simp [huv, point, units_loopless, GraphTours.edgePrice]
    · by_cases hr : rail u v = true
      · simp [GraphTours.edgePrice, point, units, huv, hr, rail_adj u v hr]
      · unfold GraphTours.edgePrice point units
        simp only [if_neg huv, if_neg hr]
        split <;> norm_num
  simp [objective, he, feasible.row_sum, City]
  norm_num

/-- The metric has a unit lower bound on each off-diagonal entry. -/
theorem lp_optimum : IsLPOptimum (GraphTours.edgePrice Petersen.adj) point := by
  refine ⟨feasible, fun x hx => ?_⟩
  rw [point_cost]
  have h (i j : City) : x i j ≤ GraphTours.edgePrice Petersen.adj i j * x i j := by
    by_cases hij : i = j
    · simp [hij, hx.diag_zero]
    · unfold GraphTours.edgePrice
      rw [if_neg hij]
      split <;> linarith [hx.nonneg i j]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [hx.row_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  unfold objective
  linarith only [hs]

def optimalTour : List City := [1, 2, 3, 4, 7, 9, 6, 8, 5]

theorem optimalTour_isTour : IsTour (0 : City) optimalTour := by
  refine ⟨by decide, by decide, ?_⟩
  intro v
  fin_cases v <;> simp [optimalTour]

theorem optimalTour_cost :
    pathCost (GraphTours.edgePrice Petersen.adj) (0 : City) optimalTour 0 = 11 := by
  simp (config := {decide := true}) only [optimalTour, pathCost, GraphTours.edgePrice,
    Petersen.adj, Petersen.neighbors, List.contains_cons, List.contains_nil, ite_true, ite_false]
  norm_num

theorem tour_cost_lower (r : City) (l : List City) (ht : IsTour r l) :
    11 ≤ pathCost (GraphTours.edgePrice Petersen.adj) r l r := by
  have h := GraphTours.valid Petersen.symm Petersen.obstruction
    Function.surjective_id ht
  norm_num [City] at h
  exact h

theorem no_sixteen_fifteenths_tour (r : City) (l : List City) (ht : IsTour r l) :
    (16 / 15 : ℝ) * objective (GraphTours.edgePrice Petersen.adj) point <
      pathCost (GraphTours.edgePrice Petersen.adj) r l r := by
  rw [point_cost]
  have h := tour_cost_lower r l ht
  norm_num at h ⊢
  linarith

#print axioms lp_optimum
#print axioms feasible
#print axioms point_cost
#print axioms optimalTour_isTour
#print axioms optimalTour_cost
#print axioms tour_cost_lower
#print axioms no_sixteen_fifteenths_tour

end
end FiveRails
