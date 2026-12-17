import Crown

/-!
The fractional crown point has the stated base value.
-/

namespace Crown

open Finset FractionalCuts

noncomputable section

variable {k : ℕ}

private theorem diameter_sum (u : Cell k) :
    (∑ v : Cell k, if u.1 = v.1 then point u v else 0) = 1 := by
  rcases u with ⟨i, b⟩
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · cases b <;> simp [Fintype.sum_bool, point]
  · intro j _ hji
    simp [hji, hji.symm]
  · simp

private theorem edge_value (u v : Cell k) :
    price u v * point u v =
      (4 * (k : ℝ) - 5) * point u v +
        (3 - 2 * (k : ℝ)) * (if u.1 = v.1 then point u v else 0) := by
  by_cases hfirst : u.1 = v.1
  · by_cases hhalf : u.2 = v.2
    · simp [price, point, hfirst, hhalf]
    · simp [price, point, hfirst, hhalf]
      ring
  · by_cases hspan : span u v = 1
    · simp [price, point, hfirst, hspan]
      ring
    · simp [price, point, hfirst, hspan]

/-- The fractional crown point has value `base k`. -/
theorem point_value (hx : SubtourFeasible (point (k := k))) :
    objective price (point (k := k)) = base k := by
  unfold objective
  simp_rw [edge_value, sum_add_distrib, ← mul_sum]
  simp_rw [hx.row_sum, diameter_sum]
  simp [base, Fintype.card_prod, Fintype.card_bool]
  ring

#print axioms point_value

end

end Crown
