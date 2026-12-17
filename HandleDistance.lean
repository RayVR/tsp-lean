import CliqueTrees

/-!
Handle cuts give a symmetric distance. Each triple perimeter is a multiple of two.
-/

namespace FractionalCuts

open Finset CutObjectives

variable {V : Type} [DecidableEq V]

/-- The handle distance counts cuts with vertices on different sides. -/
def handleDistance (F : Finset (Finset V)) (a b : V) : ℝ :=
  ∑ H ∈ F, delta H a b

/-- The handle distance is nonnegative. -/
theorem handleDistance_nonneg (F : Finset (Finset V)) (a b : V) :
    0 ≤ handleDistance F a b :=
  sum_nonneg fun H _ => delta_nonneg H a b

/-- The handle distance is symmetric. -/
theorem handleDistance_symm (F : Finset (Finset V)) (a b : V) :
    handleDistance F a b = handleDistance F b a :=
  sum_congr rfl fun H _ => delta_symm H a b

/-- The handle distance satisfies the triangle inequality. -/
theorem handleDistance_triangle (F : Finset (Finset V)) (a b c : V) :
    handleDistance F a c ≤ handleDistance F a b + handleDistance F b c := by
  unfold handleDistance
  rw [← sum_add_distrib]
  exact sum_le_sum fun H _ => delta_triangle H a b c

/-- Three positive handle distances have a minimum total value of four. -/
theorem handleDistance_four (F : Finset (Finset V)) (v a b : V)
    (h1 : 1 ≤ handleDistance F v a) (h2 : 1 ≤ handleDistance F v b)
    (h3 : 1 ≤ handleDistance F a b) :
    4 ≤ handleDistance F v a + handleDistance F v b + handleDistance F a b := by
  let q : Finset V → ℕ := fun H =>
    if (v ∈ H ↔ a ∈ H) ∧ (v ∈ H ↔ b ∈ H) then 0 else 1
  have hterm (H : Finset V) :
      delta H v a + delta H v b + delta H a b = 2 * (q H : ℝ) := by
    by_cases hv : v ∈ H <;> by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
      norm_num [delta, q, hv, ha, hb]
  let n : ℕ := ∑ H ∈ F, q H
  have heven :
      handleDistance F v a + handleDistance F v b + handleDistance F a b =
        2 * (n : ℝ) := by
    unfold handleDistance n
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      (∑ H ∈ F, ((delta H v a + delta H v b) + delta H a b)) =
          ∑ H ∈ F, 2 * (q H : ℝ) := sum_congr rfl fun H _ => hterm H
      _ = 2 * (∑ H ∈ F, q H : ℕ) := by
        push_cast
        rw [mul_sum]
  have hthree : (3 : ℝ) ≤
      handleDistance F v a + handleDistance F v b + handleDistance F a b := by
    linarith
  have hnthree : 3 ≤ 2 * n := by
    rw [heven] at hthree
    exact_mod_cast hthree
  have hnfour : 4 ≤ 2 * n := by omega
  rw [heven]
  exact_mod_cast hnfour

#print axioms handleDistance_nonneg
#print axioms handleDistance_symm
#print axioms handleDistance_triangle
#print axioms handleDistance_four

end FractionalCuts
