import CombGap
import CutObjectives

/-!
# Sharp comb cost

Each pair of cities in the same column forms one tooth. The sum of the
handle and tooth indicators is a metric on the two rows.
-/

namespace FractionalCuts

open Finset

variable {I : Type} [DecidableEq I] [Fintype I]

/-- The edge cost gives weight `1` to a row change and weight `2` to a column change. -/
def sharpCost (u v : I × Bool) : ℝ :=
  (if u.2 = v.2 then 0 else 1) + 2 * (if u.1 = v.1 then 0 else 1 : ℝ)

/-- The top row of `I × Bool` is the comb handle. -/
def sharpHandle : Finset (I × Bool) :=
  (Finset.univ : Finset (I × Bool)).filter fun u => u.2 = true

private theorem delta_sharpHandle (u v : I × Bool) :
    CutObjectives.delta sharpHandle u v = if u.2 = v.2 then 0 else 1 := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  cases a <;> cases b <;> simp [CutObjectives.delta, sharpHandle]

private theorem sum_delta_column (u v : I × Bool) :
    (∑ i : I, CutObjectives.delta (CombGap.column i) u v) =
      2 * (if u.1 = v.1 then 0 else 1 : ℝ) := by
  rw [show (∑ i : I, CutObjectives.delta (CombGap.column i) u v) =
      if u.1 = v.1 then 0 else 2 from CutObjectives.fiber_delta_sum Prod.fst u v]
  split <;> norm_num

private theorem sharpCost_eq_delta (u v : I × Bool) :
    sharpCost u v =
      CutObjectives.delta sharpHandle u v +
        ∑ i : I, CutObjectives.delta (CombGap.column i) u v := by
  rw [delta_sharpHandle, sum_delta_column, sharpCost]

/-- The metric cost equals the handle cut weight plus all column cut weights. -/
theorem sharp_price {x : (I × Bool) → (I × Bool) → ℝ}
    (hs : ∀ u v, x u v = x v u) :
    objective sharpCost x =
      cutWeight x sharpHandle + ∑ i : I, cutWeight x (CombGap.column i) := by
  have hcost :
      sharpCost (I := I) = fun u v =>
        CutObjectives.delta sharpHandle u v +
          ∑ i : I, CutObjectives.delta (CombGap.column i) u v := by
    funext u v
    exact sharpCost_eq_delta u v
  rw [hcost, CutObjectives.objective_add, CutObjectives.objective_sum,
    CutObjectives.objective_delta hs]
  congr 1
  exact Finset.sum_congr rfl fun i _ => CutObjectives.objective_delta hs (CombGap.column i)

/-- The point has cost three times the number of columns. -/
theorem sharp_point [Nontrivial I] : objective (sharpCost (I := I)) CombGap.point = 3 * (Fintype.card I : ℝ) := by
  have hcost :
      (CombGap.cost (I := I)) = fun u v =>
        sharpCost u v +
          (1 / 2 : ℝ) * ∑ i : I, CutObjectives.delta (CombGap.column i) u v := by
    funext u v
    rw [sum_delta_column, CombGap.cost, sharpCost]
    ring
  have hobj :
      objective (CombGap.cost (I := I)) CombGap.point =
        objective (sharpCost (I := I)) CombGap.point +
          (1 / 2 : ℝ) * ∑ i : I, cutWeight CombGap.point (CombGap.column i) := by
    rw [hcost, CutObjectives.objective_add, CutObjectives.objective_mul,
      CutObjectives.objective_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ =>
      CutObjectives.objective_delta CombGap.feasible.symm (CombGap.column i)
  have hval : objective (CombGap.cost (I := I)) CombGap.point = 4 * (Fintype.card I : ℝ) :=
    CombGap.point_value
  have hcols : ∑ i : I, cutWeight CombGap.point (CombGap.column i) = 2 * (Fintype.card I : ℝ) := by
    have hc : ∀ i : I, cutWeight CombGap.point (CombGap.column i) = 2 :=
      CombGap.lp_columns CombGap.point_optimal
    simp [hc,mul_comm]
  linarith

/-- The cost `sharpCost` obeys the four metric conditions on `I × Bool`. -/
theorem sharp_metric :
    (∀ u : I × Bool, sharpCost u u = 0) ∧
    (∀ u v : I × Bool, u ≠ v → 0 < sharpCost u v) ∧
    (∀ u v : I × Bool, sharpCost u v = sharpCost v u) ∧
    (∀ u v w : I × Bool, sharpCost u w ≤ sharpCost u v + sharpCost v w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp [sharpCost]
  · intro u v huv
    unfold sharpCost
    by_cases h1 : u.1 = v.1
    · have h2 : u.2 ≠ v.2 := fun h2 => huv (Prod.ext h1 h2)
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  · intro u v
    simp only [sharpCost, eq_comm (a := u.1), eq_comm (a := u.2)]
  · intro u v w
    rw [sharpCost_eq_delta, sharpCost_eq_delta, sharpCost_eq_delta]
    have h1 := CutObjectives.delta_triangle sharpHandle u v w
    have h2 :
        ∑ i : I, CutObjectives.delta (CombGap.column i) u w ≤
          ∑ i : I, CutObjectives.delta (CombGap.column i) u v +
            ∑ i : I, CutObjectives.delta (CombGap.column i) v w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        CutObjectives.delta_triangle (CombGap.column i) u v w
    linarith

#print axioms sharp_price
#print axioms sharp_point
#print axioms sharp_metric

end FractionalCuts
