import NineTurnFeasible
import NineTourMinimum
import NineTurnMixtures
import TurnArmPrice

/-!
# The cost of a specified arm weight

The edge from city 7 to city 0 has positive subtour weight.
No optimal shortcut array uses this arm at city 7.
-/

namespace NineTurns
open FractionalCuts Finset TourHull
noncomputable section

/-- A unit on the specified arm saves two or more units of cost. -/
theorem arm_inequality {T : Fin 9 → Fin 9 → Fin 9 → ℝ} {t : ℝ}
    (hn : ∀ v a b, 0 ≤ T v a b) (hs : ∀ v a b, T v a b = T v b a)
    (hd : ∀ v a, T v a a = 0)
    (hy : FractionalCuts.residual (fun i j => t * x i j) T ∈
      convexHull ℝ (points (0 : Fin 9))) :
    16 + 2 * used T 7 0 ≤ t * (44/3) := by
  have hz := (detour_totals feasible hn hd (hull_feasible hy)).1
  let q (v a : Fin 9) : ℕ := if v = 7 ∧ a = 0 then 2 else 0
  have hfin : ∀ v a b, v ≠ a → v ≠ b →
      q v a + q v b + distance a b ≤ distance v a + distance v b := by
    decide +kernel
  let p (v a : Fin 9) : ℝ := q v a
  have hp (v a b : Fin 9) (h : 0 < T v a b) :
      p v a + p v b ≤ cost v a + cost v b - cost a b := by
    have hva : v ≠ a := fun he => by rw [← he, hz] at h; exact lt_irrefl _ h
    have hvb : v ≠ b := fun he => by rw [← he, hs, hz] at h; exact lt_irrefl _ h
    rw [le_sub_iff_add_le]
    unfold p cost
    exact_mod_cast hfin v a b hva hvb
  have hle := arm_price_bound hn hs hy cost p cost_metric.2.1 hp 16 (fun _ hz => tour_lower hz)
  rw [CutObjectives.objective_comm cost _, CutObjectives.objective_mul,
    CutObjectives.objective_comm x cost, cost_x] at hle
  simpa only [p, q, ite_and, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq, Fintype.sum_ite_eq'] using hle

/-- The minimum metric factor for this point is 12/11. -/
theorem least_factor :
    IsLeast {t : ℝ | ∀ c : Fin 9 → Fin 9 → ℝ, (∀ i, c i i = 0) →
      (∀ i j, c i j = c j i) → (∀ i j, 0 ≤ c i j) →
      (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ z ∈ points (0 : Fin 9), objective c z ≤ t * objective c x} (12/11) := by
  constructor
  · apply (metric_detours_iff (by decide) 0 feasible (12/11)).mpr
    obtain ⟨hn, hs, hd, _⟩ := single_properties
    obtain ⟨hz, ht⟩ := detour_totals feasible hn hd (hull_feasible single_hull)
    exact ⟨singleTurn, hn, hs, hd, hz, ht, single_hull⟩
  intro t ht
  obtain ⟨h0, hs, hp, htr⟩ := cost_metric
  obtain ⟨z, hz, hle⟩ := ht cost h0 hs hp htr
  rw [cost_x] at hle
  linarith [tour_lower hz]

/-- The same minimum applies to signed costs with triangles only on support arms. -/
theorem least_support_factor :
    IsLeast {t : ℝ | ∀ c : Fin 9 → Fin 9 → ℝ, (∀ i j, c i j = c j i) →
      (∀ v a b, a ≠ b → 0 < x v a → 0 < x v b → c a b ≤ c v a + c v b) →
        ∃ z ∈ points (0 : Fin 9), objective c z ≤ t * objective c x} (12/11) := by
  constructor
  · apply (support_detours_iff 0 feasible (12/11)).mpr
    obtain ⟨hn, hs, hd, hsup⟩ := single_properties
    obtain ⟨hz, ht⟩ := detour_totals feasible hn hd (hull_feasible single_hull)
    exact ⟨singleTurn, hn, hs, hd, hz, hsup, ht, single_hull⟩
  intro t ht
  apply least_factor.2
  intro c _ hs _ htri
  apply ht c hs
  intro v a b _ _ _
  rw [hs v a]
  exact htri a v b

/-- All arrays at the optimum omit an arm of positive input weight. -/
theorem excluded_arm {T : Fin 9 → Fin 9 → Fin 9 → ℝ}
    (hn : ∀ v a b, 0 ≤ T v a b) (hs : ∀ v a b, T v a b = T v b a)
    (hd : ∀ v a, T v a a = 0)
    (hy : FractionalCuts.residual (fun i j => 12/11 * x i j) T ∈
      convexHull ℝ (points (0 : Fin 9))) :
    x 7 0 = 1/3 ∧ used T 7 0 = 0 := by
  have hx : weight 7 0 = 1 := by decide
  refine ⟨by simp [x, hx], le_antisymm ?_ (used_nonneg hn 7 0)⟩
  linarith [arm_inequality hn hs hd hy]

/-- Use of each arm in a fixed proportion gives a larger factor. -/
theorem proportional_lower {T : Fin 9 → Fin 9 → Fin 9 → ℝ} {t : ℝ}
    (hn : ∀ v a b, 0 ≤ T v a b) (hs : ∀ v a b, T v a b = T v b a)
    (hd : ∀ v a, T v a a = 0)
    (hy : FractionalCuts.residual (fun i j => t * x i j) T ∈
      convexHull ℝ (points (0 : Fin 9)))
    (hu : ∀ v a, used T v a = (t - 1) * x v a) :
    23 / 21 ≤ t := by
  have h := arm_inequality hn hs hd hy
  have hx : weight 7 0 = 1 := by decide
  rw [hu, x, hx, Nat.cast_one] at h
  linarith

/-- The subset bounds on a full pairing preserve the optimum of 23/21. -/
theorem least_balanced_factor :
    IsLeast {t : ℝ | 1 ≤ t ∧ ∃ P, Paired x P ∧ (∀ S ∈ sides (Fin 9), defect P S ≤ 0) ∧
      FractionalCuts.residual (fun i j => t * x i j) (fun v a b => (t-1) * P v a b) ∈
        convexHull ℝ (points (0 : Fin 9))} (23/21) := by
  constructor
  · refine ⟨by norm_num, pairing, pairing_balanced.1, pairing_balanced.2, ?_⟩
    rw [show (23:ℝ)/21 - 1 = 2/21 by norm_num]
    exact pair_hull
  rintro t ⟨h, P, hp, _, hy⟩
  refine proportional_lower ?_ ?_ ?_ hy ?_
  · intro v a b
    exact mul_nonneg (sub_nonneg.mpr h) (hp.1.nonneg v a b)
  · intro v a b
    rw [hp.1.symm v a b]
  · intro v a
    rw [hp.1.diag, mul_zero]
  · intro v a
    rw [used, ← mul_sum, ← used, hp.2]

#print axioms arm_inequality
#print axioms least_factor
#print axioms least_support_factor
#print axioms excluded_arm
#print axioms proportional_lower
#print axioms least_balanced_factor

end
end NineTurns
