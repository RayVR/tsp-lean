import RegularPaths

/-!
# Row cut on the regular paths

The `across` cut adds the weights on pairs in one row.
If this cut is less than one, all cities in that row are on the same side of the cut.
-/

namespace RegularPaths
open Finset FractionalCuts CutObjectives

variable {k p : ℕ}

/-- The `across` cut is zero or more for each city set. -/
theorem across_nonneg (hk : 2 ≤ k) (S : Finset (City k p)) (j : Fin (p+1)) :
    0 ≤ across S j := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  unfold across
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun t _ => ?_) (by norm_num)
  refine mul_nonneg (delta_nonneg S (i,j) (t,j)) ?_
  unfold row
  split_ifs
  · norm_num
  · positivity

/-- If the `across` cut is less than one, all cities in row `j` are on the same side of `S`. -/
theorem across_small (hk : 2 ≤ k) (S : Finset (City k p)) (j : Fin (p+1))
    (ht : across S j < 1) :
    ∀ a b : Fin k, (a,j) ∈ S ↔ (b,j) ∈ S := by
  let A : Finset (Fin k) := univ.filter (fun i => (i,j) ∈ S)
  let B : Finset (Fin k) := univ.filter (fun i => (i,j) ∉ S)
  have hsum : across S j = ((A.card : ℝ) * (B.card : ℝ)) / ((k : ℝ) - 1) := by
    unfold across
    have hinnerA : ∀ i ∈ A,
        (∑ t : Fin k, delta S (i,j) (t,j) * row i t) =
          (B.card : ℝ) * (1 / ((k : ℝ) - 1)) := by
      intro i hi
      have hiS : (i,j) ∈ S := (mem_filter.mp hi).2
      rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun t => (t,j) ∈ S)]
      have h0 : ∑ t ∈ A, delta S (i,j) (t,j) * row i t = 0 :=
        sum_eq_zero fun t htS => by simp [delta, hiS, (mem_filter.mp htS).2]
      have h1 : ∑ t ∈ B, delta S (i,j) (t,j) * row i t =
          ∑ _t ∈ B, (1 / ((k : ℝ) - 1)) := by
        refine sum_congr rfl fun t htS => ?_
        have htN : (t,j) ∉ S := (mem_filter.mp htS).2
        have hne : i ≠ t := fun hit => htN (hit ▸ hiS)
        simp [delta, row, hiS, htN, hne]
      rw [show (univ : Finset (Fin k)).filter (fun t => (t,j) ∈ S) = A from rfl,
          show (univ : Finset (Fin k)).filter (fun t => ¬ (t,j) ∈ S) = B from rfl,
          h0, zero_add, h1, sum_const, nsmul_eq_mul]
    have hinnerB : ∀ i ∈ B,
        (∑ t : Fin k, delta S (i,j) (t,j) * row i t) =
          (A.card : ℝ) * (1 / ((k : ℝ) - 1)) := by
      intro i hi
      have hiN : (i,j) ∉ S := (mem_filter.mp hi).2
      rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun t => (t,j) ∈ S)]
      have h0 : ∑ t ∈ B, delta S (i,j) (t,j) * row i t = 0 :=
        sum_eq_zero fun t htS => by simp [delta, hiN, (mem_filter.mp htS).2]
      have h1 : ∑ t ∈ A, delta S (i,j) (t,j) * row i t =
          ∑ _t ∈ A, (1 / ((k : ℝ) - 1)) := by
        refine sum_congr rfl fun t htS => ?_
        have htM : (t,j) ∈ S := (mem_filter.mp htS).2
        have hne : i ≠ t := fun hit => hiN (hit ▸ htM)
        simp [delta, row, hiN, htM, hne]
      rw [show (univ : Finset (Fin k)).filter (fun t => (t,j) ∈ S) = A from rfl,
          show (univ : Finset (Fin k)).filter (fun t => ¬ (t,j) ∈ S) = B from rfl,
          h0, add_zero, h1, sum_const, nsmul_eq_mul]
    rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun i => (i,j) ∈ S)]
    rw [show (univ : Finset (Fin k)).filter (fun i => (i,j) ∈ S) = A from rfl,
        show (univ : Finset (Fin k)).filter (fun i => ¬ (i,j) ∈ S) = B from rfl]
    rw [sum_congr rfl hinnerA, sum_congr rfl hinnerB, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hcard : A.card + B.card = k := by
    simpa [A, B] using filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset (Fin k))) (p := fun i => (i,j) ∈ S)
  have hside : A.card = 0 ∨ B.card = 0 := by
    by_contra hne
    push_neg at hne
    have ha : 1 ≤ A.card := Nat.pos_of_ne_zero hne.1
    have hb : 1 ≤ B.card := Nat.pos_of_ne_zero hne.2
    have haR : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast ha
    have hbR : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hb
    have hcardR : (A.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hcard
    have hprodR : (k : ℝ) - 1 ≤ (A.card : ℝ) * (B.card : ℝ) := by nlinarith
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hge : 1 ≤ across S j := by
      rw [hsum]
      exact (one_le_div hpos).mpr hprodR
    linarith
  intro a b
  rcases hside with hA | hB
  · have hA0 : A = ∅ := card_eq_zero.mp hA
    have haS : (a,j) ∉ S := fun hmem =>
      not_mem_empty a (hA0 ▸ mem_filter.mpr ⟨mem_univ a, hmem⟩)
    have hbS : (b,j) ∉ S := fun hmem =>
      not_mem_empty b (hA0 ▸ mem_filter.mpr ⟨mem_univ b, hmem⟩)
    exact ⟨fun hmem => (haS hmem).elim, fun hmem => (hbS hmem).elim⟩
  · have hB0 : B = ∅ := card_eq_zero.mp hB
    have haS : (a,j) ∈ S := by
      by_contra hmem
      exact not_mem_empty a (hB0 ▸ mem_filter.mpr ⟨mem_univ a, hmem⟩)
    have hbS : (b,j) ∈ S := by
      by_contra hmem
      exact not_mem_empty b (hB0 ▸ mem_filter.mpr ⟨mem_univ b, hmem⟩)
    exact ⟨fun _ => hbS, fun _ => haS⟩

#print axioms across_nonneg
#print axioms across_small

end RegularPaths
