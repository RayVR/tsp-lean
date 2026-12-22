import RingWeight
import RingFlow
import RingParity
import RingData
import PrismObstruction

/-!
# Metric tour bound on unit-rung rings

Each rung has weight one. Only adjacent columns have edges between them.
Each set of edges across a gap has total weight one.
An open path starts at a column with minimum rung cost.
The path costs no more than the fractional flow.
The walk uses each rung. Only the first rung can have a second copy.

For odd `n ≥ 5`, `x n 1` has a metric tour of cost `(1 + 1 / n) * objective c (x n 1)` or less
for each symmetric metric.
The rule with free marginals fails for each `α < 2 - 2 / n`.
At `α = 2 - 2 / n`, the `traversePerm` family obeys `RailBridge.PartitionBounds`.
-/

namespace PrismBarrier

open Finset
open scoped BigOperators

noncomputable section

/-- Metric tour bound for a subtour point with unit rungs and adjacent-column support.
Only a rung of minimum cost can have a second copy. -/
theorem ring_tour_bound {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {z : City n → City n → ℝ}
    (hz : FractionalCuts.SubtourFeasible z)
    (hr : ∀ i, z (i, false) (i, true) = 1)
    (hs : ∀ i j a t, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → z (i, a) (j, t) = 0)
    (r : City n) {c : City n → City n → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (1 + 1 / (n : ℝ)) * FractionalCuts.objective c z := by
  have hunit : ∀ i : Fin n, ∑ a : Bool, ∑ t : Bool, transition z i a t = 1 :=
    bundle_unit hn hz hr hs
  have hbal : ∀ i t, (∑ a : Bool, transition z i a t) = ∑ a : Bool, transition z (i + 1) t a :=
    ring_flow_balance hn hz hr hs hunit
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨b, _, hb⟩ :=
    exists_min_image (univ : Finset (Fin n)) (fun i : Fin n => c (i, false) (i, true)) hne
  obtain ⟨u, v, hmatch, _, hflow⟩ :=
    ring_flow_support b (transition z) (fun i a t => c (i, a) (i + 1, !t))
      (fun i a t => hz.nonneg (i, a) (i + 1, !t)) (hunit b) (fun i t _ => hbal i t)
  obtain ⟨l, hl, htour⟩ := ring_parity r b u v hmatch hc h0 htri
  have hc_nonneg : ∀ x y : City n, 0 ≤ c x y := by
    intro x y
    have h := htri x y x
    rw [h0, hc y x] at h
    linarith
  have hH_nonneg :
      0 ≤ ∑ i : Fin n, ∑ a : Bool, ∑ t : Bool, transition z i a t * c (i, a) (i + 1, !t) :=
    sum_nonneg fun i _ => sum_nonneg fun a _ => sum_nonneg fun t _ =>
      mul_nonneg (hz.nonneg (i, a) (i + 1, !t)) (hc_nonneg (i, a) (i + 1, !t))
  have hobj :
      FractionalCuts.objective c z =
        (∑ i : Fin n, ∑ a : Bool, ∑ t : Bool, transition z i a t * c (i, a) (i + 1, !t)) +
          ∑ i : Fin n, c (i, false) (i, true) := by
    rw [ring_objective hn hz.symm hz.diag_zero hs hc]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hr i, one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb_mul : (n : ℝ) * c (b, false) (b, true) ≤ ∑ i : Fin n, c (i, false) (i, true) := by
    calc
      (n : ℝ) * c (b, false) (b, true)
          = ∑ _i : Fin n, c (b, false) (b, true) := by simp
      _ ≤ ∑ i : Fin n, c (i, false) (i, true) :=
          sum_le_sum fun i _ => hb i (mem_univ i)
  have hb_le : c (b, false) (b, true) ≤ (1 / (n : ℝ)) * FractionalCuts.objective c z := by
    rw [hobj, one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
    have hmul : c (b, false) (b, true) * (n : ℝ) = (n : ℝ) * c (b, false) (b, true) :=
      mul_comm _ _
    linarith
  refine ⟨l, hl, htour.trans ?_⟩
  have hcomb :
      (∑ i : Fin n, c (i, u i) (i + 1, !(v i))) +
          (∑ i : Fin n, c (i, false) (i, true)) ≤
        FractionalCuts.objective c z := by
    rw [hobj]
    linarith
  linarith

/-- For `n ≥ 3`, a permutation family for `x n 1` obeys `RailBridge.PartitionBounds` at `α = 2 - 2 / n`. -/
theorem x_one_sharp_partitionBounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ σ : Fin n → Equiv.Perm (City n),
      (∀ p : Fin n, 0 ≤ uniformWeight n p) ∧
      (∑ p : Fin n, uniformWeight n p = 1) ∧
      (∀ v w : City n,
        PooledRounding.factorMarginal (uniformWeight n) σ v w ≤
          (2 - 2 / (n : ℝ)) * x n 1 v w) ∧
      RailBridge.PartitionBounds
        (fun _ : Fin n => (id : City n × City n → City n × City n))
        (fun p => PooledRounding.factorEdges (σ p))
        (uniformWeight n)
        (fun e : City n × City n =>
          ((2 - 2 / (n : ℝ)) * x n 1 e.1 e.2 -
            PooledRounding.factorMarginal (uniformWeight n) σ e.1 e.2) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha_lo : 2 / (n : ℝ) ≤ (1 : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hratio : (2 * (n : ℝ) - 2) / ((n : ℝ) * (2 - (1 : ℝ))) = 2 - 2 / (n : ℝ) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
  simpa only [hratio] using exists_sharp_partitionBounds hn ha_lo le_rfl

/-- For odd `n ≥ 5`, `x n 1` is subtour feasible and obeys `1 + 1 / n < 2 - 2 / n`.
Each symmetric metric has a tour of cost `(1 + 1 / n) * objective c (x n 1)` or less.
Only one rung can have a second copy before the shortcuts.
Free-marginal `PartitionBounds` fails for each `α < 2 - 2 / n`.
At `α = 2 - 2 / n`, the `traversePerm` family obeys `RailBridge.PartitionBounds`. -/
theorem x_one_separation {n : ℕ} [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) :
    FractionalCuts.SubtourFeasible (x n 1) ∧
    (1 + 1 / (n : ℝ) < 2 - 2 / (n : ℝ)) ∧
    (∀ (r : City n) (c : City n → City n → ℝ),
      (∀ u v, c u v = c v u) →
      (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      ∃ l, TSPRealTours.IsTour r l ∧
        TSPRealTours.pathCost c r l r ≤
          (1 + 1 / (n : ℝ)) * FractionalCuts.objective c (x n 1)) ∧
    (∀ α : ℝ, α < 2 - 2 / (n : ℝ) →
      ∀ (I : Type) [Fintype I] (μ : I → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
        ∀ σ : I → Equiv.Perm (City n),
          ¬ RailBridge.PartitionBounds (fun _ : I => id)
            (fun i => PooledRounding.factorEdges (σ i)) μ
            (fun e : City n × City n =>
              (α * x n 1 e.1 e.2 - PooledRounding.factorMarginal μ σ e.1 e.2) / 4)) ∧
    (∃ σ : Fin n → Equiv.Perm (City n),
      (∀ p : Fin n, 0 ≤ uniformWeight n p) ∧
      (∑ p : Fin n, uniformWeight n p = 1) ∧
      (∀ v w : City n,
        PooledRounding.factorMarginal (uniformWeight n) σ v w ≤
          (2 - 2 / (n : ℝ)) * x n 1 v w) ∧
      RailBridge.PartitionBounds
        (fun _ : Fin n => (id : City n × City n → City n × City n))
        (fun p => PooledRounding.factorEdges (σ p))
        (uniformWeight n)
        (fun e : City n × City n =>
          ((2 - 2 / (n : ℝ)) * x n 1 e.1 e.2 -
            PooledRounding.factorMarginal (uniformWeight n) σ e.1 e.2) / 4)) := by
  have hn3 : 3 ≤ n := by omega
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hfail : ∀ α : ℝ, α < 2 - 2 / (n : ℝ) →
      FractionalCuts.SubtourFeasible (x n 1) ∧
      ∀ (I : Type) [Fintype I] (μ : I → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
        ∀ σ : I → Equiv.Perm (City n),
          ¬ RailBridge.PartitionBounds (fun _ : I => id)
            (fun i => PooledRounding.factorEdges (σ i)) μ
            (fun e : City n × City n =>
              (α * x n 1 e.1 e.2 - PooledRounding.factorMarginal μ σ e.1 e.2) / 4) := by
    intro α hα
    have hsmall : α * (n : ℝ) * (2 - (1 : ℝ)) < 2 * (n : ℝ) - 2 := by
      have hmul := mul_lt_mul_of_pos_right hα hn_pos
      have hrhs : (2 - 2 / (n : ℝ)) * (n : ℝ) = 2 * (n : ℝ) - 2 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    exact failure_below hn3 hodd (by norm_num) le_rfl (by linarith) hsmall
  have hgap : 1 + 1 / (n : ℝ) < 2 - 2 / (n : ℝ) := by
    have hdiv : 3 / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    have hsum : 1 / (n : ℝ) + 2 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith
  have hfeas : FractionalCuts.SubtourFeasible (x n 1) := (hfail (1 + 1 / (n : ℝ)) hgap).1
  refine ⟨hfeas, hgap, ?_, fun α hα => (hfail α hα).2, x_one_sharp_partitionBounds hn3⟩
  intro r c hc h0 htri
  exact ring_tour_bound hn3 hfeas x_one_rung x_one_support r hc h0 htri

#print axioms ring_tour_bound
#print axioms x_one_sharp_partitionBounds
#print axioms x_one_separation

end

end PrismBarrier
