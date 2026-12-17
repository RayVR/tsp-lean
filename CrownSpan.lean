import CrownCuts

namespace Crown

open Finset CutObjectives

private theorem threshold_diff_sum {n : ℕ} (a b : Fin n) :
    (∑ i : Fin n, if decide (a < i) ≠ decide (b < i) then (1 : ℝ) else 0) =
      (Nat.dist a.val b.val : ℝ) := by
  wlog hab : a ≤ b generalizing a b
  · calc
      (∑ i : Fin n, if decide (a < i) ≠ decide (b < i) then (1 : ℝ) else 0) =
          ∑ i : Fin n, if decide (b < i) ≠ decide (a < i) then (1 : ℝ) else 0 := by
            apply sum_congr rfl
            intro i _
            simp only [ne_comm]
      _ = (Nat.dist b.val a.val : ℝ) := threshold_diff_sum b a
      _ = (Nat.dist a.val b.val : ℝ) := by rw [Nat.dist_comm]
  have hfilter :
      (univ.filter fun i : Fin n => decide (a < i) ≠ decide (b < i)) = Ioc a b := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Ioc]
    by_cases hai : a < i <;> by_cases hbi : b < i <;> simp [hai, hbi]
    · omega
    · omega
  calc
    (∑ i : Fin n, if decide (a < i) ≠ decide (b < i) then (1 : ℝ) else 0) =
        ((univ.filter fun i : Fin n => decide (a < i) ≠ decide (b < i)).card : ℝ) := by
          exact_mod_cast
            (card_filter (fun i : Fin n => decide (a < i) ≠ decide (b < i)) univ).symm
    _ = ((Ioc a b).card : ℝ) := by rw [hfilter]
    _ = (b.val - a.val : ℕ) := by rw [Fin.card_Ioc]
    _ = Nat.dist a.val b.val := by rw [Nat.dist_eq_sub_of_le hab]

private theorem threshold_equal_sum {n : ℕ} (a b : Fin n) :
    (∑ i : Fin n, if decide (a < i) = decide (b < i) then (1 : ℝ) else 0) =
      (n - Nat.dist a.val b.val : ℕ) := by
  have hdiff := threshold_diff_sum a b
  have hall :
      (∑ i : Fin n, if decide (a < i) = decide (b < i) then (1 : ℝ) else 0) +
        (∑ i : Fin n, if decide (a < i) ≠ decide (b < i) then (1 : ℝ) else 0) = n := by
    rw [← sum_add_distrib]
    have hpoint (i : Fin n) :
        (if decide (a < i) = decide (b < i) then (1 : ℝ) else 0) +
          (if decide (a < i) ≠ decide (b < i) then 1 else 0) = 1 := by
      by_cases h : decide (a < i) = decide (b < i) <;> simp [h]
    simp_rw [hpoint]
    simp
  have hle : Nat.dist a.val b.val ≤ n := by
    unfold Nat.dist
    omega
  rw [Nat.cast_sub hle]
  linarith

theorem semicircle_sum {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (f : V → Cell k) (u v : V) :
    (∑ i : Fin (2 * k), delta (semicircle f i) u v) = (span (f u) (f v) : ℝ) := by
  have hsame (i : Fin (2 * k)) (hh : (f u).2 = (f v).2) :
      delta (semicircle f i) u v =
        if decide ((f u).1 < i) ≠ decide ((f v).1 < i) then 1 else 0 := by
    unfold delta semicircle
    simp only [mem_filter, mem_univ, true_and]
    cases hu : (f u).2 <;> cases hv : (f v).2
    all_goals
      by_cases hui : (f u).1 < i <;> by_cases hvi : (f v).1 < i <;>
        simp [hu, hv, hui, hvi] at *
  have hopposite (i : Fin (2 * k)) (hh : (f u).2 ≠ (f v).2) :
      delta (semicircle f i) u v =
        if decide ((f u).1 < i) = decide ((f v).1 < i) then 1 else 0 := by
    unfold delta semicircle
    simp only [mem_filter, mem_univ, true_and]
    cases hu : (f u).2 <;> cases hv : (f v).2
    all_goals
      by_cases hui : (f u).1 < i <;> by_cases hvi : (f v).1 < i <;>
        simp [hu, hv, hui, hvi] at *
  by_cases hh : (f u).2 = (f v).2
  · calc
      (∑ i : Fin (2 * k), delta (semicircle f i) u v) =
          ∑ i : Fin (2 * k),
            if decide ((f u).1 < i) ≠ decide ((f v).1 < i) then 1 else 0 := by
              apply sum_congr rfl
              intro i _
              exact hsame i hh
      _ = (Nat.dist (f u).1.val (f v).1.val : ℝ) :=
        threshold_diff_sum (f u).1 (f v).1
      _ = (span (f u) (f v) : ℝ) := by simp [span, hh]
  · calc
      (∑ i : Fin (2 * k), delta (semicircle f i) u v) =
          ∑ i : Fin (2 * k),
            if decide ((f u).1 < i) = decide ((f v).1 < i) then 1 else 0 := by
              apply sum_congr rfl
              intro i _
              exact hopposite i hh
      _ = ((2 * k - Nat.dist (f u).1.val (f v).1.val : ℕ) : ℝ) :=
        threshold_equal_sum (f u).1 (f v).1
      _ = (span (f u) (f v) : ℝ) := by simp [span, hh]

#print axioms semicircle_sum

end Crown
