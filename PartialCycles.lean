import CycleIncidence
import MissedBudget
import ProportionalRepair

/-!
# Metric tours from partial cycles

Suppose the probability of a visit to each vertex is at least `a`.
Then `(1 - a) * x i j / 2` suffices for repairs on each ordered pair.
If the off-diagonal marginal equals `a * x`, the factor is `2 - a`.
For an optimum, it suffices to bound the marginal on tight cuts and to respect the support.
-/

namespace PooledRounding

open Finset FractionalCuts TSPRealTours

variable {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    {x c : V → V → ℝ} {p : I → ℝ} {σ : I → Equiv.Perm V} {a : ℝ}

/-- Vertex support probability `a` or more gives `RailBridge.PartitionBounds` with charge `(1 - a) * x e.1 e.2 / 2`. -/
theorem cycle_completion (hx : SubtourFeasible x)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hσ : ∀ s, (σ s).IsCycle) (ha : a ≤ 1)
    (hcov : ∀ i : V, a ≤ ∑ s, if i ∈ (σ s).support then p s else 0) :
    RailBridge.PartitionBounds (fun _ : I => (id : V × V → V × V))
      (fun s => factorEdges (σ s)) p (fun e => (1 - a) * x e.1 e.2 / 2) := by
  refine RailBridge.partition_of_misses
    (id : V × V → V × V) (fun s => (σ s).support) p
    (fun e => (1 - a) * x e.1 e.2 / 2)
    (fun e => div_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hx.nonneg e.1 e.2)) (by norm_num))
    (fun _ => 0)
    (by
      rw [sum_const_zero]
      exact sum_nonneg fun s _ => by split_ifs; exacts [hp s, le_rfl])
    ?_ (fun s => factorEdges (σ s)) hp
    (fun s f hf => cycle_labels (σ s) (hσ s) f hf)
  intro A hA hAc
  have ⟨v, hv⟩ := hA
  have hAuniv : A ≠ univ := fun h => by simp [h] at hAc
  have hmiss :
      (∑ s, if Disjoint A (σ s).support then p s else 0) +
        (∑ s, if v ∈ (σ s).support then p s else 0) ≤ 1 := by
    rw [← sum_add_distrib, ← hp1]
    refine sum_le_sum fun s _ => ?_
    by_cases hdisj : Disjoint A (σ s).support
    · have hv' : v ∉ (σ s).support := disjoint_left.mp hdisj hv
      simp [hdisj, hv']
    · simp only [hdisj, ↓reduceIte, zero_add]
      split_ifs
      · exact le_rfl
      · exact hp s
  have hcap := ordered_capacity x hx.symm (1 - a) A
  have hsub : 2 ≤ cutWeight x A := hx.subtour A hA hAuniv
  have hcovv := hcov v
  dsimp only [id]
  rw [sum_const_zero, add_zero, hcap]
  nlinarith

/-- A cycle family with off-diagonal marginal `a * x` gives a tour of cost `(2 - a) * objective c x` or less. -/
theorem tour_of_partial_cycles (r : V) (hx : SubtourFeasible x)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hσ : ∀ s, (σ s).IsCycle) (ha : a ≤ 1)
    (hM : ∀ i j, i ≠ j → factorMarginal p σ i j = a * x i j)
    (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (2 - a) * objective c x := by
  have hcov : ∀ i : V, a ≤ ∑ s, if i ∈ (σ s).support then p s else 0 := by
    intro i
    have hdeg : degree (factorMarginal p σ) i = a * degree x i := by
      unfold degree cutWeight crossWeight
      rw [sum_singleton, sum_singleton, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => by simp [h] at hj
      exact hM i j hij
    have hms := marginal_support p σ i
    rw [hx.degree_two i] at hdeg
    linarith
  have hpb := cycle_completion hx hp hp1 hσ ha hcov
  rw [show 2 - a = a + 2 * (1 - a) by ring]
  exact tour_of_proportional_repair r hp hp1 σ hx hM hpb hc h0 ht

/-- A vertex bound and the tight cut weights of the cycle distribution suffice for optima. -/
theorem tour_of_tight_cycles (r : V) (hx : SubtourFeasible x)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hσ : ∀ s, (σ s).IsCycle) (ha : a ≤ 1)
    (hcov : ∀ i : V, a ≤ ∑ s, if i ∈ (σ s).support then p s else 0)
    (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hsupp : ∀ i j, i ≠ j → x i j = 0 → factorMarginal p σ i j = 0)
    {t : ℝ} (hcut : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight x A = 2 → cutWeight (factorMarginal p σ) A ≤ 2 * t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (t + 2 * (1 - a)) * objective c x := by
  exact tour_of_tight_repair r hp hp1 σ hx hc h0 ht hmin hsupp hcut
    (cycle_completion hx hp hp1 hσ ha hcov)

#print axioms cycle_completion
#print axioms tour_of_partial_cycles
#print axioms tour_of_tight_cycles

end PooledRounding
