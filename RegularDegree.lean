import RegularPaths

/-!
# Degree of the regular-path point
-/

namespace RegularPaths

open Finset FractionalCuts CutObjectives

noncomputable section

variable {k p : ℕ}

/-- Each endpoint row has total weight one. -/
theorem row_total (hk : 2 ≤ k) (i : Fin k) : (∑ j, row i j) = 1 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < k := by exact_mod_cast hk
    linarith
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [row, if_pos, add_zero]
  have hterm : ∀ j ∈ (univ.erase i), row i j = 1 / ((k : ℝ) - 1) := by
    intro j hj
    rw [row, if_neg]
    exact ne_of_mem_erase hj |>.symm
  calc
    ∑ j ∈ univ.erase i, row i j =
        ∑ _j ∈ univ.erase i, 1 / ((k : ℝ) - 1) := sum_congr rfl hterm
    _ = 1 := by
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      field_simp

theorem point_symm (u v : City k p) : point u v = point v u := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  simp [point, vertical, row, eq_comm, and_comm, or_comm]

theorem point_nonneg (hk : 2 ≤ k) (u v : City k p) : 0 ≤ point u v := by
  have hden : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < k := by exact_mod_cast hk
    linarith
  have hrow (i j : Fin k) : 0 ≤ row i j := by
    unfold row
    split <;> positivity
  have hver (i j : Fin (p + 1)) : 0 ≤ vertical i j := by
    unfold vertical
    split <;> norm_num
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  unfold point
  apply add_nonneg
  · apply add_nonneg
    · split <;> simp [hver]
    · split <;> simp [hrow]
  · split <;> simp [hrow]

theorem point_diag (u : City k p) : point u u = 0 := by
  rcases u with ⟨i, a⟩
  simp [point, vertical, row]

private theorem next_sum (j : Fin (p + 1)) :
    (∑ t : Fin (p + 1), if j.val + 1 = t.val then (1 : ℝ) else 0) =
      if j = Fin.last p then 0 else 1 := by
  by_cases hj : j = Fin.last p
  · subst j
    rw [if_pos rfl]
    apply sum_eq_zero
    intro t _
    split
    · rename_i h
      have ht := t.isLt
      have hlast : (Fin.last p).val = p := rfl
      omega
    · rfl
  · have hjlt : j.val + 1 < p + 1 := by
      have hle : j.val ≤ p := by omega
      have hne : j.val ≠ p := by
        intro he
        apply hj
        exact Fin.ext (by simpa using he)
      omega
    let t : Fin (p + 1) := ⟨j.val + 1, hjlt⟩
    rw [sum_eq_single t]
    · simp [t, hj]
    · intro q _ hqt
      have hval : j.val + 1 ≠ q.val := by
        intro h
        exact hqt (Fin.ext (by simpa [t] using h.symm))
      simp [hval]
    · simp

private theorem prev_sum (j : Fin (p + 1)) :
    (∑ t : Fin (p + 1), if t.val + 1 = j.val then (1 : ℝ) else 0) =
      if j = 0 then 0 else 1 := by
  by_cases hj : j = 0
  · subst j
    apply sum_eq_zero
    intro t _
    split
    · rename_i h
      simp at h
    · rfl
  · have hjpos : 0 < j.val := Fin.pos_iff_ne_zero.mpr hj
    let t : Fin (p + 1) := ⟨j.val - 1, by omega⟩
    rw [sum_eq_single t]
    · simp [t, hj]
      omega
    · intro q _ hqt
      have hval : q.val + 1 ≠ j.val := by
        intro h
        exact hqt (Fin.ext (by simp [t]; omega))
      simp [hval]
    · simp

private theorem vertical_total (j : Fin (p + 1)) :
    (∑ t, vertical j t) =
      (if j = Fin.last p then 0 else 1) + (if j = 0 then 0 else 1) := by
  have hsplit (t : Fin (p + 1)) :
      vertical j t =
        (if j.val + 1 = t.val then (1 : ℝ) else 0) +
          if t.val + 1 = j.val then 1 else 0 := by
    unfold vertical
    by_cases hnext : j.val + 1 = t.val
    · by_cases hprev : t.val + 1 = j.val
      · omega
      · simp [hnext, hprev]
    · by_cases hprev : t.val + 1 = j.val
      · simp [hnext, hprev]
      · simp [hnext, hprev]
  simp_rw [hsplit, sum_add_distrib, next_sum, prev_sum]

private theorem point_rows (hk : 2 ≤ k) (hp : 1 ≤ p) (v : City k p) :
    ∑ u, point v u = 2 := by
  rcases v with ⟨i, j⟩
  rw [Fintype.sum_prod_type]
  have hv : (∑ a : Fin k, ∑ b : Fin (p + 1),
      if i = a then vertical j b else 0) = ∑ b, vertical j b := by
    rw [sum_eq_single i]
    · simp
    · intro a _ hai
      simp [Ne.symm hai]
    · simp
  have hb : (∑ a : Fin k, ∑ b : Fin (p + 1),
      if j = 0 ∧ b = 0 then row i a else 0) =
      if j = 0 then ∑ a, row i a else 0 := by
    by_cases hj : j = 0
    · subst j
      simp
    · simp [hj]
  have ht : (∑ a : Fin k, ∑ b : Fin (p + 1),
      if j = Fin.last p ∧ b = Fin.last p then row i a else 0) =
      if j = Fin.last p then ∑ a, row i a else 0 := by
    by_cases hj : j = Fin.last p
    · subst j
      simp
    · simp [hj]
  have hrewrite :
      (∑ a : Fin k, ∑ b : Fin (p + 1), point (i, j) (a, b)) =
        (∑ b : Fin (p + 1), vertical j b) +
          (if j = 0 then ∑ a : Fin k, row i a else 0) +
          (if j = Fin.last p then ∑ a : Fin k, row i a else 0) := by
    simp only [point, sum_add_distrib]
    rw [hv, hb, ht]
  rw [hrewrite, vertical_total, row_total hk]
  have hne : (0 : Fin (p + 1)) ≠ Fin.last p := by
    apply Fin.ne_of_val_ne
    simp
    omega
  have hp0 : p ≠ 0 := by omega
  by_cases hlast : j = Fin.last p <;> by_cases hzero : j = 0 <;>
    simp [hlast, hzero, hne, hp0] <;> norm_num

theorem point_degree (hk : 2 ≤ k) (hp : 1 ≤ p) (v : City k p) :
    degree point v = 2 := by
  rw [degree, cutWeight, crossWeight, sum_singleton]
  calc
    ∑ u ∈ {v}ᶜ, point v u = ∑ u, point v u := by
      rw [← sum_add_sum_compl {v}, sum_singleton, point_diag, zero_add]
    _ = 2 := point_rows hk hp v

#print axioms row_total
#print axioms point_symm
#print axioms point_nonneg
#print axioms point_diag
#print axioms point_degree

end

end RegularPaths
