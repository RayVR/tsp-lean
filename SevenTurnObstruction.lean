import Mathlib

namespace SevenTurnObstruction

open Finset

/-- The six unordered pairs of four incident ports. -/
def uses : Fin 6 → Fin 4 → Bool :=
  ![![true, true, false, false],
    ![true, false, true, false],
    ![true, false, false, true],
    ![false, true, true, false],
    ![false, true, false, true],
    ![false, false, true, true]]

/-- Local pair choices agree on each edge of the complement of a seven-cycle. -/
def Compatible (P : Fin 7 → Fin 6) : Bool :=
  decide (∀ v,
    uses (P v) 0 == uses (P (v + 2)) 2 &&
    uses (P v) 1 == uses (P (v + 3)) 3)

/-- A source or sink uses the two chords on one cyclic side. -/
def sameSign (P : Fin 7 → Fin 6) : Finset (Fin 7) :=
  Finset.univ.filter fun v => P v = 0 ∨ P v = 5

/-- The law gives each local pair equal mass. -/
def UniformA {J : Type} [Fintype J] (w : J → ℝ) (P : J → Fin 7 → Fin 6) : Prop :=
  ∀ v q, ∑ j, w j * (if P j v = q then (1 : ℝ) else 0) = 1 / 6

private theorem compatible_at {P : Fin 7 → Fin 6} (hP : Compatible P = true) (v : Fin 7) :
    uses (P v) 0 = uses (P (v + 2)) 2 ∧
      uses (P v) 1 = uses (P (v + 3)) 3 := by
  have h : ∀ v,
      uses (P v) 0 = uses (P (v + 2)) 2 ∧
        uses (P v) 1 = uses (P (v + 3)) 3 := by
    simpa [Compatible, Bool.and_eq_true] using hP
  exact h v

private theorem pair_eq_zero {q : Fin 6} (h0 : uses q 0 = true) (h1 : uses q 1 = true) :
    q = 0 := by
  fin_cases q <;> simp_all [uses, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem pair_eq_five {q : Fin 6} (h2 : uses q 2 = true) (h3 : uses q 3 = true) :
    q = 5 := by
  fin_cases q <;> simp_all [uses, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem first_three (q : Fin 6) :
    uses q 0 = true ∨ uses q 1 = true ∨ uses q 2 = true := by
  fin_cases q <;> simp_all [uses, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem zero_two_three (q : Fin 6) :
    uses q 0 = true ∨ uses q 2 = true ∨ uses q 3 = true := by
  fin_cases q <;> simp_all [uses, Matrix.cons_val_zero, Matrix.cons_val_succ]

@[simp] private theorem add_one_two (u : Fin 7) : (u + 1) + 2 = u + 3 := by
  fin_cases u <;> rfl

@[simp] private theorem add_five_two (u : Fin 7) : (u + 5) + 2 = u := by
  fin_cases u <;> rfl

@[simp] private theorem add_five_three (u : Fin 7) : (u + 5) + 3 = u + 1 := by
  fin_cases u <;> rfl

@[simp] private theorem add_three_two (u : Fin 7) : (u + 3) + 2 = u + 5 := by
  fin_cases u <;> rfl

@[simp] private theorem add_four_three (u : Fin 7) : (u + 4) + 3 = u := by
  fin_cases u <;> rfl

@[simp] private theorem add_six_one (u : Fin 7) : (u + 6) + 1 = u := by
  fin_cases u <;> rfl

private theorem not_source_one {P : Fin 7 → Fin 6} (hP : Compatible P = true) (u : Fin 7) :
    ¬(P u = 0 ∧ P (u + 1) = 0) := by
  rintro ⟨hu, hu1⟩
  have h2 : uses (P (u + 3)) 2 = true := by
    simpa [hu1, uses] using (compatible_at hP (u + 1)).1.symm
  have h3 : uses (P (u + 3)) 3 = true := by
    simpa [hu, uses] using (compatible_at hP u).2.symm
  have hu3 : P (u + 3) = 5 := pair_eq_five h2 h3
  have h0 : uses (P (u + 5)) 0 = false := by
    simpa [hu, uses] using (compatible_at hP (u + 5)).1
  have h1 : uses (P (u + 5)) 1 = false := by
    simpa [hu1, uses] using (compatible_at hP (u + 5)).2
  have h2' : uses (P (u + 5)) 2 = false := by
    simpa [hu3, uses] using (compatible_at hP (u + 3)).1.symm
  rcases first_three (P (u + 5)) with h | h | h <;> simp_all

private theorem not_source_two {P : Fin 7 → Fin 6} (hP : Compatible P = true) (u : Fin 7) :
    ¬(P u = 0 ∧ P (u + 2) = 0) := by
  rintro ⟨hu, hu2⟩
  have h := (compatible_at hP u).1
  simp [hu, hu2, uses, Matrix.cons_val_zero, Matrix.cons_val_succ] at h

private theorem not_source_three {P : Fin 7 → Fin 6} (hP : Compatible P = true) (u : Fin 7) :
    ¬(P u = 0 ∧ P (u + 3) = 0) := by
  rintro ⟨hu, hu3⟩
  have h := (compatible_at hP u).2
  simp [hu, hu3, uses, Matrix.cons_val_zero, Matrix.cons_val_succ] at h

private theorem source_unique {P : Fin 7 → Fin 6} (hP : Compatible P = true)
    {u v : Fin 7} (hu : P u = 0) (hv : P v = 0) : u = v := by
  have h1 := not_source_one hP u
  have h2 := not_source_two hP u
  have h3 := not_source_three hP u
  have h4 := not_source_three hP (u + 4)
  have h5 := not_source_two hP (u + 5)
  have h6 := not_source_one hP (u + 6)
  fin_cases u <;> fin_cases v <;> simp_all

private theorem not_sink_one {P : Fin 7 → Fin 6} (hP : Compatible P = true) (u : Fin 7) :
    ¬(P u = 5 ∧ P (u + 1) = 5) := by
  rintro ⟨hu, hu1⟩
  have h0 : uses (P (u + 5)) 0 = true := by
    simpa [hu, uses] using (compatible_at hP (u + 5)).1
  have h1 : uses (P (u + 5)) 1 = true := by
    simpa [hu1, uses] using (compatible_at hP (u + 5)).2
  have hu5 : P (u + 5) = 0 := pair_eq_zero h0 h1
  have h0' : uses (P (u + 3)) 0 = false := by
    simpa [hu5, uses] using (compatible_at hP (u + 3)).1
  have h2 : uses (P (u + 3)) 2 = false := by
    simpa [hu1, uses] using (compatible_at hP (u + 1)).1.symm
  have h3 : uses (P (u + 3)) 3 = false := by
    simpa [hu, uses] using (compatible_at hP u).2.symm
  rcases zero_two_three (P (u + 3)) with h | h | h <;> simp_all

private theorem not_sink_two {P : Fin 7 → Fin 6} (hP : Compatible P = true) (u : Fin 7) :
    ¬(P u = 5 ∧ P (u + 2) = 5) := by
  rintro ⟨hu, hu2⟩
  have h := (compatible_at hP u).1
  simp [hu, hu2, uses, Matrix.cons_val_zero, Matrix.cons_val_succ] at h

private theorem not_sink_three {P : Fin 7 → Fin 6} (hP : Compatible P = true) (u : Fin 7) :
    ¬(P u = 5 ∧ P (u + 3) = 5) := by
  rintro ⟨hu, hu3⟩
  have h := (compatible_at hP u).2
  simp [hu, hu3, uses, Matrix.cons_val_zero, Matrix.cons_val_succ] at h

private theorem sink_unique {P : Fin 7 → Fin 6} (hP : Compatible P = true)
    {u v : Fin 7} (hu : P u = 5) (hv : P v = 5) : u = v := by
  have h1 := not_sink_one hP u
  have h2 := not_sink_two hP u
  have h3 := not_sink_three hP u
  have h4 := not_sink_three hP (u + 4)
  have h5 := not_sink_two hP (u + 5)
  have h6 := not_sink_one hP (u + 6)
  fin_cases u <;> fin_cases v <;> simp_all

theorem sameSign_le_two (P : Fin 7 → Fin 6) (hP : Compatible P = true) :
    (sameSign P).card ≤ 2 := by
  classical
  rw [sameSign, filter_or]
  calc
    ((univ.filter fun v => P v = 0) ∪ (univ.filter fun v => P v = 5)).card ≤
        (univ.filter fun v => P v = 0).card + (univ.filter fun v => P v = 5).card :=
      card_union_le _ _
    _ ≤ 2 := by
      have hsource : (univ.filter fun v => P v = 0).card ≤ 1 :=
        card_le_one.mpr fun u hu v hv => source_unique hP (mem_filter.mp hu).2 (mem_filter.mp hv).2
      have hsink : (univ.filter fun v => P v = 5).card ≤ 1 :=
        card_le_one.mpr fun u hu v hv => sink_unique hP (mem_filter.mp hu).2 (mem_filter.mp hv).2
      omega

private theorem sameSign_cast (P : Fin 7 → Fin 6) :
    ((sameSign P).card : ℝ) =
      ∑ v, ((if P v = 0 then (1 : ℝ) else 0) +
        if P v = 5 then (1 : ℝ) else 0) := by
  classical
  rw [sameSign, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases h0 : P v = 0 <;> by_cases h5 : P v = 5 <;> simp_all

theorem no_uniform_pairs
    {J : Type} [Fintype J]
    (w : J → ℝ) (P : J → Fin 7 → Fin 6)
    (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1)
    (hP : ∀ j, Compatible (P j) = true)
    (hsource : ∀ v, ∑ j, w j * (if P j v = 0 then (1 : ℝ) else 0) = 1 / 6)
    (hsink : ∀ v, ∑ j, w j * (if P j v = 5 then (1 : ℝ) else 0) = 1 / 6) :
    False := by
  classical
  have hle :
      ∑ j, w j * ((sameSign (P j)).card : ℝ) ≤ 2 := by
    calc
      ∑ j, w j * ((sameSign (P j)).card : ℝ) ≤ ∑ j, w j * 2 := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast sameSign_le_two (P j) (hP j)) (hw j)
      _ = 2 := by rw [← sum_mul, hs]; norm_num
  have heq :
      ∑ j, w j * ((sameSign (P j)).card : ℝ) = 7 / 3 := by
    simp_rw [sameSign_cast]
    calc
      ∑ j, w j * ∑ v,
          ((if P j v = 0 then 1 else 0) + if P j v = 5 then 1 else 0) =
          ∑ j, ∑ v, w j *
            ((if P j v = 0 then 1 else 0) + if P j v = 5 then 1 else 0) := by
            apply sum_congr rfl
            intro j _
            rw [mul_sum]
      _ = ∑ v, ∑ j, w j *
            ((if P j v = 0 then 1 else 0) + if P j v = 5 then 1 else 0) := by
              rw [sum_comm]
      _ =
          ∑ v, ((∑ j, w j * if P j v = 0 then 1 else 0) +
            ∑ j, w j * if P j v = 5 then 1 else 0) := by
            apply sum_congr rfl
            intro v _
            rw [← sum_add_distrib]
            congr 1
            funext j
            ring
      _ = 7 / 3 := by simp_rw [hsource, hsink]; norm_num
  linarith

theorem no_uniform_A
    {J : Type} [Fintype J]
    (w : J → ℝ) (P : J → Fin 7 → Fin 6)
    (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1)
    (hP : ∀ j, Compatible (P j) = true)
    (hA : UniformA w P) :
    False :=
  no_uniform_pairs w P hw hs hP (fun v => hA v 0) (fun v => hA v 5)

#print axioms sameSign_le_two
#print axioms no_uniform_pairs
#print axioms no_uniform_A

end SevenTurnObstruction
