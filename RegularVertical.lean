import RegularPaths

/-!
The vertical edges and the two end rows give the cut weight.
-/

namespace RegularPaths

open Finset FractionalCuts CutObjectives

noncomputable section

variable {k p : ℕ}

private theorem forward_sum (f : Fin (p + 1) → Fin (p + 1) → ℝ) :
    (∑ i, ∑ j, if i.val + 1 = j.val then f i j else 0) =
      ∑ j : Fin p, f j.castSucc j.succ := by
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (∑ j, if (Fin.last p).val + 1 = j.val then f (Fin.last p) j else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : j.val < p + 1 := j.isLt
    have hne : p + 1 ≠ j.val := by omega
    simp [hne]
  rw [hlast, add_zero]
  apply sum_congr rfl
  intro i _
  have heq (j : Fin (p + 1)) :
      i.castSucc.val + 1 = j.val ↔ j = i.succ := by
    constructor
    · intro h
      apply Fin.ext
      simpa using h.symm
    · rintro rfl
      simp
  simp_rw [heq]
  simp

private theorem reverse_sum (f : Fin (p + 1) → Fin (p + 1) → ℝ) :
    (∑ i, ∑ j, if j.val + 1 = i.val then f i j else 0) =
      ∑ j : Fin p, f j.succ j.castSucc := by
  rw [sum_comm]
  exact forward_sum fun i j => f j i

/-- The vertical sum contains the two directions of each edge. -/
theorem vertical_sum (f : Fin (p + 1) → Fin (p + 1) → ℝ) :
    (∑ i, ∑ j, f i j * vertical i j) =
      ∑ j : Fin p, (f j.castSucc j.succ + f j.succ j.castSucc) := by
  have hsplit (i j : Fin (p + 1)) :
      (if i.val + 1 = j.val ∨ j.val + 1 = i.val then f i j else 0) =
        (if i.val + 1 = j.val then f i j else 0) +
          if j.val + 1 = i.val then f i j else 0 := by
    by_cases hij : i.val + 1 = j.val <;> by_cases hji : j.val + 1 = i.val
    · omega
    · simp [hij, hji]
    · simp [hij, hji]
    · simp [hij, hji]
  simp only [vertical, mul_ite, mul_one, mul_zero, hsplit, sum_add_distrib]
  rw [forward_sum, reverse_sum, ← sum_add_distrib]

private theorem vertical_part (S : Finset (City k p)) :
    (∑ u : City k p, ∑ v : City k p,
      delta S u v * if u.1 = v.1 then vertical u.2 v.2 else 0) =
        2 * ∑ i, along S i := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, if_true]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [vertical_sum]
  unfold along
  calc
    (∑ j : Fin p,
      (delta S (i, j.castSucc) (i, j.succ) +
        delta S (i, j.succ) (i, j.castSucc))) =
        ∑ j : Fin p, 2 * delta S (i, j.castSucc) (i, j.succ) := by
      apply sum_congr rfl
      intro j _
      rw [delta_symm S (i, j.succ) (i, j.castSucc)]
      ring
    _ = 2 * ∑ j : Fin p, delta S (i, j.castSucc) (i, j.succ) := by
      rw [mul_sum]

private theorem row_part (S : Finset (City k p)) (q : Fin (p + 1)) :
    (∑ u : City k p, ∑ v : City k p,
      delta S u v * if u.2 = q ∧ v.2 = q then row u.1 v.1 else 0) =
        ∑ i : Fin k, ∑ t : Fin k, delta S (i, q) (t, q) * row i t := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, if_true]
  simp

/-- The cut weight is the sum of the column and end-row terms. -/
theorem cut_point
    (hs : ∀ a b : City k p, point a b = point b a) (S : Finset (City k p)) :
    cutWeight point S =
      (∑ i, along S i) + across S 0 + across S (Fin.last p) := by
  rw [← objective_delta hs S]
  unfold objective point across
  simp only [mul_add, sum_add_distrib]
  rw [vertical_part, row_part, row_part]
  ring

#print axioms vertical_sum
#print axioms cut_point

end

end RegularPaths
