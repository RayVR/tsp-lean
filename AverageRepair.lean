import PricedForest
import RealRepairs

/-!
# Metric tours from weighted two-factors and repair matrices

Each two-factor has a repair matrix and a charge at each city.
The cut inequalities bound the cost of the repair.
The metric tour cost is at most the weighted mean of the individual cost bounds.
The repair matrices can be asymmetric.
-/

namespace AverageRepair

open Finset
open scoped BigOperators

noncomputable section

/-- For nonnegative weights with sum `1`, the value at one index is equal to or less than
the weighted sum. -/
theorem exists_le_weighted_average {I : Type*} [Fintype I]
    {μ f : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1) :
    ∃ i : I, f i ≤ ∑ j : I, μ j * f j := by
  have hne : (univ : Finset I).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hzero : (∑ i : I, μ i) = 0 := by
      change (∑ i ∈ (univ : Finset I), μ i) = 0
      rw [h, sum_empty]
    linarith
  obtain ⟨i₀, _, hi₀⟩ := exists_min_image univ f hne
  refine ⟨i₀, ?_⟩
  calc
    f i₀ = (∑ j : I, μ j) * f i₀ := by rw [hμ1, one_mul]
    _ = ∑ j : I, μ j * f i₀ := sum_mul _ _ _
    _ ≤ ∑ j : I, μ j * f j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀ j (mem_univ j)) (hμ0 j)

/-- One two-factor and one nonnegative repair matrix with deficit cut sum `12` or more
give a metric tour with cost `objective c y + objective c z / 3` or less. -/
theorem tour_of_twoFactor_deficit {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    (r : V) {y z c : V → V → ℝ}
    (hy : FactorGadget.TwoFactor y)
    (hznonneg : ∀ v w, 0 ≤ z v w)
    (a : V → ℝ) (ha : ∑ v : V, a v ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (∀ v w, y v w = 1 → (v ∈ A ↔ w ∈ A)) →
      12 ≤ FractionalCuts.cutWeight z A + ∑ v ∈ A, a v)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        FractionalCuts.objective c y + FractionalCuts.objective c z / 3 := by
  have hcn : ∀ v w, 0 ≤ c v w := fun v w => by linarith [h0 v, htri v w v, hc w v]
  obtain ⟨F, _, hconn, hFcost⟩ :=
    PricedForest.priced_forest_deficit_general hznonneg a ha hcut hcn
  obtain ⟨l, hl, htour⟩ := RealRepairs.tour_of_twoFactor_and_repair r hy hconn
  refine ⟨l, hl, ?_⟩
  have hle := htour c hc h0 htri
  linarith

/-- A weighted family of two-factors and nonnegative repair matrices gives a metric tour
with cost `∑ i, μ i * (objective c (y i) + objective c (z i) / 3)` or less. -/
theorem tour_of_average_repair {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    {I : Type*} [Fintype I] (r : V)
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    {y z : I → V → V → ℝ} (a : I → V → ℝ)
    (hy : ∀ i, FactorGadget.TwoFactor (y i))
    (hznonneg : ∀ i v w, 0 ≤ z i v w)
    (ha : ∀ i, ∑ v : V, a i v ≤ 12)
    (hcut : ∀ i (A : Finset V), A.Nonempty → Aᶜ.Nonempty →
      (∀ v w, y i v w = 1 → (v ∈ A ↔ w ∈ A)) →
      12 ≤ FractionalCuts.cutWeight (z i) A + ∑ v ∈ A, a i v)
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        ∑ i : I, μ i * (FractionalCuts.objective c (y i) + FractionalCuts.objective c (z i) / 3) := by
  obtain ⟨i₀, hi₀⟩ :=
    exists_le_weighted_average hμ0 hμ1
      (f := fun i => FractionalCuts.objective c (y i) + FractionalCuts.objective c (z i) / 3)
  obtain ⟨l, hl, hcost⟩ :=
    tour_of_twoFactor_deficit r (hy i₀) (hznonneg i₀) (a i₀) (ha i₀) (hcut i₀) hc h0 htri
  exact ⟨l, hl, hcost.trans hi₀⟩

/-- A bound on each entry `ρ * x v w` gives the bound `ρ * objective c x`
on the weighted objective sum. -/
theorem weighted_objective_le {V : Type} [Fintype V] {I : Type*} [Fintype I]
    {μ : I → ℝ} {y z : I → V → V → ℝ} {x c : V → V → ℝ} {ρ : ℝ}
    (hcn : ∀ v w, 0 ≤ c v w)
    (hdom : ∀ v w, (∑ i : I, μ i * (y i v w + z i v w / 3)) ≤ ρ * x v w) :
    (∑ i : I, μ i * (FractionalCuts.objective c (y i) + FractionalCuts.objective c (z i) / 3)) ≤
      ρ * FractionalCuts.objective c x := by
  have hlhs :
      (∑ i : I, μ i * (FractionalCuts.objective c (y i) + FractionalCuts.objective c (z i) / 3)) =
        (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, c v w * (∑ i : I, μ i * (y i v w + z i v w / 3)) := by
    unfold FractionalCuts.objective
    calc
      (∑ i : I, μ i * ((1 / 2 : ℝ) * (∑ v : V, ∑ w : V, c v w * y i v w) +
          (1 / 2 : ℝ) * (∑ v : V, ∑ w : V, c v w * z i v w) / 3))
          = ∑ i : I, (1 / 2 : ℝ) * ∑ v : V, ∑ w : V,
              c v w * (μ i * (y i v w + z i v w / 3)) := by
        refine sum_congr rfl fun i _ => ?_
        have hsplit :
            (∑ v : V, ∑ w : V, c v w * (μ i * (y i v w + z i v w / 3))) =
              μ i * (∑ v : V, ∑ w : V, c v w * y i v w) +
                (μ i / 3) * (∑ v : V, ∑ w : V, c v w * z i v w) := by
          simp_rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
          ring
        rw [hsplit]
        ring
      _ = (1 / 2 : ℝ) * ∑ i : I, ∑ v : V, ∑ w : V,
            c v w * (μ i * (y i v w + z i v w / 3)) := by
        rw [← mul_sum]
      _ = (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, ∑ i : I,
            c v w * (μ i * (y i v w + z i v w / 3)) := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm]
      _ = (1 / 2 : ℝ) * ∑ v : V, ∑ w : V,
            c v w * (∑ i : I, μ i * (y i v w + z i v w / 3)) := by
        congr 1
        refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        rw [← mul_sum]
  rw [hlhs]
  calc
    (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, c v w * (∑ i : I, μ i * (y i v w + z i v w / 3))
        ≤ (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, c v w * (ρ * x v w) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
      exact mul_le_mul_of_nonneg_left (hdom v w) (hcn v w)
    _ = ρ * FractionalCuts.objective c x := by
      unfold FractionalCuts.objective
      have hterm :
          (∑ v : V, ∑ w : V, c v w * (ρ * x v w)) =
            ρ * ∑ v : V, ∑ w : V, c v w * x v w := by
        simp_rw [mul_sum]
        refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        ring
      rw [hterm]
      ring

/-- A bound on each entry `ρ * x v w` on the weighted family gives a metric tour
with cost `ρ * objective c x` or less. -/
theorem tour_of_average_repair_bound {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    {I : Type*} [Fintype I] (r : V)
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    {y z : I → V → V → ℝ} (a : I → V → ℝ)
    (hy : ∀ i, FactorGadget.TwoFactor (y i))
    (hznonneg : ∀ i v w, 0 ≤ z i v w)
    (ha : ∀ i, ∑ v : V, a i v ≤ 12)
    (hcut : ∀ i (A : Finset V), A.Nonempty → Aᶜ.Nonempty →
      (∀ v w, y i v w = 1 → (v ∈ A ↔ w ∈ A)) →
      12 ≤ FractionalCuts.cutWeight (z i) A + ∑ v ∈ A, a i v)
    {x : V → V → ℝ} {ρ : ℝ}
    (hdom : ∀ v w, (∑ i : I, μ i * (y i v w + z i v w / 3)) ≤ ρ * x v w)
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ ρ * FractionalCuts.objective c x := by
  have hcn : ∀ v w, 0 ≤ c v w := fun v w => by linarith [h0 v, htri v w v, hc w v]
  obtain ⟨l, hl, hcost⟩ :=
    tour_of_average_repair r hμ0 hμ1 a hy hznonneg ha hcut hc h0 htri
  exact ⟨l, hl, hcost.trans (weighted_objective_le hcn hdom)⟩

#print axioms exists_le_weighted_average
#print axioms tour_of_twoFactor_deficit
#print axioms tour_of_average_repair
#print axioms weighted_objective_le
#print axioms tour_of_average_repair_bound

end

end AverageRepair
