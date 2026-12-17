import OddMatching

/-!
# Coupling of two finite mixtures

The coupling has the two marginals and each specified block mass.
-/

namespace OddMatching

open Finset

noncomputable section

/-- Two finite marginals have a coupling with the specified block masses. -/
theorem coupling {I J A B : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (p : I → ℝ) (q : J → ℝ) (u : I → A) (v : J → B)
    (D : A → B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hD : ∀ a b, 0 ≤ D a b)
    (hrow : ∀ a, ∑ b, D a b = ∑ i, if u i = a then p i else 0)
    (hcol : ∀ b, ∑ a, D a b = ∑ j, if v j = b then q j else 0) :
    ∃ w : I → J → ℝ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = p i) ∧
      (∀ j, ∑ i, w i j = q j) ∧
      ∀ a b, (∑ i, ∑ j, if u i = a ∧ v j = b then w i j else 0) = D a b := by
  let P : A → ℝ := fun a => ∑ i, if u i = a then p i else 0
  let Q : B → ℝ := fun b => ∑ j, if v j = b then q j else 0
  let w : I → J → ℝ := fun i j =>
    D (u i) (v j) * (p i / P (u i)) * (q j / Q (v j))
  have hP_nonneg (a : A) : 0 ≤ P a := by
    exact sum_nonneg fun i _ => by
      by_cases hi : u i = a <;> simp [hi, hp]
  have hQ_nonneg (b : B) : 0 ≤ Q b := by
    exact sum_nonneg fun j _ => by
      by_cases hj : v j = b <;> simp [hj, hq]
  have hp_le (i : I) : p i ≤ P (u i) := by
    change p i ≤ ∑ j, if u j = u i then p j else 0
    have hle := single_le_sum (s := univ) (f := fun j => if u j = u i then p j else 0)
      (fun j _ => by
        change 0 ≤ if u j = u i then p j else 0
        split
        · exact hp j
        · exact le_rfl) (mem_univ i)
    simpa using hle
  have hq_le (j : J) : q j ≤ Q (v j) := by
    change q j ≤ ∑ i, if v i = v j then q i else 0
    have hle := single_le_sum (s := univ) (f := fun i => if v i = v j then q i else 0)
      (fun i _ => by
        change 0 ≤ if v i = v j then q i else 0
        split
        · exact hq i
        · exact le_rfl) (mem_univ j)
    simpa using hle
  have hP_zero (i : I) (h : P (u i) = 0) : p i = 0 := by
    linarith [hp i, hp_le i]
  have hQ_zero (j : J) (h : Q (v j) = 0) : q j = 0 := by
    linarith [hq j, hq_le j]
  have hD_row_zero (a : A) (b : B) (h : P a = 0) : D a b = 0 := by
    have hsum : ∑ c, D a c = 0 := by
      calc
        ∑ c, D a c = P a := hrow a
        _ = 0 := h
    have hle : D a b ≤ ∑ c, D a c :=
      single_le_sum (fun c _ => hD a c) (mem_univ b)
    linarith [hD a b]
  have hD_col_zero (a : A) (b : B) (h : Q b = 0) : D a b = 0 := by
    have hsum : ∑ c, D c b = 0 := by
      calc
        ∑ c, D c b = Q b := hcol b
        _ = 0 := h
    have hle : D a b ≤ ∑ c, D c b :=
      single_le_sum (fun c _ => hD c b) (mem_univ a)
    linarith [hD a b]
  have hp_fiber (a : A) : ∑ i ∈ univ.filter (fun i => u i = a), p i = P a := by
    rw [sum_filter]
  have hq_fiber (b : B) : ∑ j ∈ univ.filter (fun j => v j = b), q j = Q b := by
    rw [sum_filter]
  have hq_cond (a : A) :
      (∑ j, D a (v j) * (q j / Q (v j))) = ∑ b, D a b := by
    rw [← sum_fiberwise (univ : Finset J) v (fun j => D a (v j) * (q j / Q (v j)))]
    apply sum_congr rfl
    intro b _
    have hterm : ∑ j ∈ univ.filter (fun j => v j = b),
        D a (v j) * (q j / Q (v j)) = D a b := by
      calc
        _ = ∑ j ∈ univ.filter (fun j => v j = b), D a b * (q j / Q b) := by
          apply sum_congr rfl
          intro j hj
          rw [(mem_filter.mp hj).2]
        _ = D a b * ((∑ j ∈ univ.filter (fun j => v j = b), q j) / Q b) := by
          rw [sum_div, ← mul_sum]
        _ = D a b := by
          rw [hq_fiber]
          by_cases hb : Q b = 0
          · rw [hb, hD_col_zero a b hb]
            simp
          · simp [hb]
    exact hterm
  have hp_cond (b : B) :
      (∑ i, D (u i) b * (p i / P (u i))) = ∑ a, D a b := by
    rw [← sum_fiberwise (univ : Finset I) u (fun i => D (u i) b * (p i / P (u i)))]
    apply sum_congr rfl
    intro a _
    calc
      _ = ∑ i ∈ univ.filter (fun i => u i = a), D a b * (p i / P a) := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = D a b * ((∑ i ∈ univ.filter (fun i => u i = a), p i) / P a) := by
        rw [sum_div, ← mul_sum]
      _ = D a b := by
        rw [hp_fiber]
        by_cases ha : P a = 0
        · rw [ha, hD_row_zero a b ha]
          simp
        · simp [ha]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact mul_nonneg (mul_nonneg (hD _ _) (div_nonneg (hp i) (hP_nonneg _)))
      (div_nonneg (hq j) (hQ_nonneg _))
  · intro i
    unfold w
    calc
      ∑ j, D (u i) (v j) * (p i / P (u i)) * (q j / Q (v j)) =
          (p i / P (u i)) * ∑ j, D (u i) (v j) * (q j / Q (v j)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = (p i / P (u i)) * P (u i) := by rw [hq_cond, hrow]
      _ = p i := by
        by_cases hi : P (u i) = 0
        · rw [hi, hP_zero i hi]
          simp
        · field_simp
  · intro j
    unfold w
    calc
      ∑ i, D (u i) (v j) * (p i / P (u i)) * (q j / Q (v j)) =
          (∑ i, D (u i) (v j) * (p i / P (u i))) * (q j / Q (v j)) := by
        rw [sum_mul]
      _ = Q (v j) * (q j / Q (v j)) := by rw [hp_cond, hcol]
      _ = q j := by
        by_cases hj : Q (v j) = 0
        · rw [hj, hQ_zero j hj]
          simp
        · field_simp
  · intro a b
    unfold w
    calc
      (∑ i, ∑ j, if u i = a ∧ v j = b then
          D (u i) (v j) * (p i / P (u i)) * (q j / Q (v j)) else 0) =
          ∑ i ∈ univ.filter (fun i => u i = a),
            ∑ j ∈ univ.filter (fun j => v j = b),
              D (u i) (v j) * (p i / P (u i)) * (q j / Q (v j)) := by
        simp only [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : u i = a
        · simp [hi]
        · simp [hi]
      _ = ∑ i ∈ univ.filter (fun i => u i = a),
          ∑ j ∈ univ.filter (fun j => v j = b),
            D a b * (p i / P a) * (q j / Q b) := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
      _ = D a b *
          ((∑ i ∈ univ.filter (fun i => u i = a), p i) / P a) *
          ((∑ j ∈ univ.filter (fun j => v j = b), q j) / Q b) := by
        rw [sum_div, sum_div]
        calc
          ∑ i ∈ univ.filter (fun i => u i = a),
              ∑ j ∈ univ.filter (fun j => v j = b),
                D a b * (p i / P a) * (q j / Q b) =
              ∑ i ∈ univ.filter (fun i => u i = a),
                (D a b * (p i / P a)) *
                  ∑ j ∈ univ.filter (fun j => v j = b), q j / Q b := by
            apply sum_congr rfl
            intro i _
            rw [mul_sum]
          _ = (∑ i ∈ univ.filter (fun i => u i = a), D a b * (p i / P a)) *
                ∑ j ∈ univ.filter (fun j => v j = b), q j / Q b := by
            rw [sum_mul]
          _ = D a b * (∑ i ∈ univ.filter (fun i => u i = a), p i / P a) *
                ∑ j ∈ univ.filter (fun j => v j = b), q j / Q b := by
            have hinner :
                (∑ i ∈ univ.filter (fun i => u i = a), D a b * (p i / P a)) =
                  D a b * ∑ i ∈ univ.filter (fun i => u i = a), p i / P a := by
              rw [mul_sum]
            rw [hinner]
      _ = D a b := by
        rw [hp_fiber, hq_fiber]
        by_cases hDa : D a b = 0
        · simp [hDa]
        have hPa : P a ≠ 0 := fun h => hDa (hD_row_zero a b h)
        have hQb : Q b ≠ 0 := fun h => hDa (hD_col_zero a b h)
        field_simp

#print axioms coupling

end

end OddMatching
