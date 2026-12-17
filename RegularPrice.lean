import RegularPaths

/-!
# Metric and objective value for regular paths

The `price` function gives a metric if `1 ≤ p`.
Its objective value on `point` is `k * (1 + 2 / p)`.
-/

namespace RegularPaths
open Finset FractionalCuts CutObjectives
noncomputable section

variable {k p : ℕ}

/-- The price function obeys the metric axioms. -/
theorem price_metric (hp : 1 ≤ p) :
    (∀ v : City k p, price v v = 0) ∧
    (∀ a b : City k p, a ≠ b → 0 < price a b) ∧
    (∀ a b : City k p, price a b = price b a) ∧
    ∀ a b c : City k p, price a c ≤ price a b + price b c := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    simp [price]
  · intro a b hab
    unfold price
    by_cases hcol : a.1 = b.1
    · have hpos : a.2 ≠ b.2 := fun h => hab (Prod.ext hcol h)
      have hval : (a.2.val : ℝ) ≠ b.2.val := fun h =>
        hpos (Fin.ext (Nat.cast_injective h))
      have habs : 0 < |(a.2.val : ℝ) - b.2.val| :=
        abs_pos.mpr (sub_ne_zero.mpr hval)
      simp only [hcol, ↓reduceIte, add_zero]
      exact div_pos habs hp0
    · simp only [hcol, ↓reduceIte]
      have h1 : 0 ≤ |(a.2.val : ℝ) - b.2.val| / p :=
        div_nonneg (abs_nonneg _) hp0.le
      have h2 : 0 < 2 / (p : ℝ) := div_pos (by norm_num) hp0
      linarith
  · intro a b
    simp only [price, abs_sub_comm, eq_comm (a := a.1)]
  · intro a b c
    unfold price
    have h1 : |(a.2.val : ℝ) - c.2.val| / p ≤
        |(a.2.val : ℝ) - b.2.val| / p + |(b.2.val : ℝ) - c.2.val| / p := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) hp0.le
    have h2 : (if a.1 = c.1 then (0 : ℝ) else 2 / (p : ℝ)) ≤
        (if a.1 = b.1 then 0 else 2 / (p : ℝ)) +
        (if b.1 = c.1 then 0 else 2 / (p : ℝ)) := by
      have hpos : 0 ≤ 2 / (p : ℝ) := div_nonneg (by norm_num) hp0.le
      by_cases hab : a.1 = b.1
      · simp [hab]
      · by_cases hbc : b.1 = c.1
        · simp [hab, hbc]
        · split_ifs <;> linarith
    linarith

private theorem price_mul_vertical (u v : City k p) :
    price u v * (if u.1 = v.1 then vertical u.2 v.2 else 0) =
      (1 / (p : ℝ)) * (if u.1 = v.1 then vertical u.2 v.2 else 0) := by
  by_cases hcol : u.1 = v.1
  · simp only [hcol, ↓reduceIte, price, add_zero, vertical]
    split_ifs with h
    · rcases h with h1 | h2
      · have hsub : (u.2.val : ℝ) - v.2.val = -1 := by
          have : (u.2.val : ℝ) + 1 = v.2.val := by exact_mod_cast h1
          linarith
        rw [hsub]
        norm_num [div_eq_mul_inv]
      · have hsub : (u.2.val : ℝ) - v.2.val = 1 := by
          have : (v.2.val : ℝ) + 1 = u.2.val := by exact_mod_cast h2
          linarith
        rw [hsub]
        norm_num [div_eq_mul_inv]
    · ring
  · simp [hcol]

private theorem price_mul_end_row (r : Fin (p + 1)) (u v : City k p) :
    price u v * (if u.2 = r ∧ v.2 = r then row u.1 v.1 else 0) =
      (2 / (p : ℝ)) * (if u.2 = r ∧ v.2 = r then row u.1 v.1 else 0) := by
  by_cases hr : u.2 = r ∧ v.2 = r
  · simp only [hr, and_self, ↓reduceIte, price, row]
    rw [sub_self, abs_zero, zero_div, zero_add]
    split_ifs <;> ring
  · simp [hr]

private theorem sum_end_row (r : Fin (p + 1)) (hr : ∀ i : Fin k, (∑ j, row i j) = 1) :
    (∑ u : City k p, ∑ v : City k p,
      if u.2 = r ∧ v.2 = r then row u.1 v.1 else 0) = (k : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner (i : Fin k) (a : Fin (p + 1)) :
      (∑ j : Fin k, ∑ b : Fin (p + 1), if a = r ∧ b = r then row i j else 0) =
        if a = r then 1 else 0 := by
    by_cases ha : a = r
    · simp only [ha, true_and, ↓reduceIte, sum_ite_eq', mem_univ]
      exact hr i
    · simp [ha]
  simp_rw [hinner]
  simp

/-- The objective value of `point` is `k * (1 + 2 / p)`. -/
theorem point_price (hp : 1 ≤ p) (hx : SubtourFeasible (point (k:=k) (p:=p)))
    (hr : ∀ i : Fin k, (∑ j, row i j) = 1) :
    objective price (point (k:=k) (p:=p)) = (k : ℝ) * (1 + 2 / (p : ℝ)) := by
  have hterm (u v : City k p) :
      price u v * point u v =
        (1 / (p : ℝ)) * point u v +
        (1 / (p : ℝ)) * (if u.2 = 0 ∧ v.2 = 0 then row u.1 v.1 else 0) +
        (1 / (p : ℝ)) * (if u.2 = Fin.last p ∧ v.2 = Fin.last p then row u.1 v.1 else 0) := by
    have h1 := price_mul_vertical u v
    have h2 := price_mul_end_row (0 : Fin (p + 1)) u v
    have h3 := price_mul_end_row (Fin.last p) u v
    unfold point
    rw [mul_add, mul_add, h1, h2, h3]
    ring
  have htotal : (∑ u : City k p, ∑ v : City k p, point u v) =
      2 * (k : ℝ) * ((p : ℝ) + 1) := by
    simp [hx.row_sum, Fintype.card_prod]
    ring
  have hp0 : (p : ℝ) ≠ 0 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    exact this.ne'
  unfold objective
  simp_rw [hterm, sum_add_distrib, ← mul_sum]
  rw [htotal, sum_end_row 0 hr, sum_end_row (Fin.last p) hr]
  field_simp
  ring

#print axioms price_metric
#print axioms point_price

end
end RegularPaths
