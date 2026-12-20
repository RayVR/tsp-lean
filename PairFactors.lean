import ReliableRank
import PricedForest
import ProportionalRepair

/-!
# Metric tours from pairs on the same cycle

For each pair in a connected set, the probability of different cycles is at most `t`.
This gives the repair capacity `t * x i j / 2` on each ordered pair.
For off-diagonal marginal `a * x`, the factor is `a + 2 * t`.
For an optimum, a tight-cut bound of `2 * u` on a supported marginal gives factor `u + 2 * t`.
-/

namespace PooledRounding

open Finset FractionalCuts TSPRealTours RailBridge
open scoped BigOperators

noncomputable section

/-- A pair separation limit `t` on a connected set `F` gives `PartitionBounds` with edge charge
`t * x e.1 e.2 / 2`. -/
theorem pair_completion
    {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (σ : I → Equiv.Perm V)
    (F : Finset (V × V)) (hF : Connected id F)
    {t : ℝ} (ht : 0 ≤ t)
    (hsep : ∀ e ∈ F, ∀ f : I → V → V, (∀ i v, f i v = f i (σ i v)) →
      (∑ i, if f i e.1 ≠ f i e.2 then p i else 0) ≤ t) :
    PartitionBounds (fun _ : I => (id : V × V → V × V)) (fun i => factorEdges (σ i)) p
      (fun e => t * x e.1 e.2 / 2) := by
  refine partition_of_pairs (g := (id : V × V → V × V)) (fun i => factorEdges (σ i)) p hp F hF ht
    (fun e he f hf => hsep e he f fun i v =>
      hf i (v, σ i v) ((mem_factorEdges (σ i) v (σ i v)).mpr rfl))
    ?_
  intro P f hf
  have hdef := PricedForest.partition_bound_deficit (y := fun _ _ => (0 : ℝ))
    (z := fun u v => 6 * x u v) (fun u v => mul_nonneg (by norm_num) (hx.nonneg u v))
    (fun _ => (0 : ℝ)) (by simp)
    (fun A hAne hAcne _ => by
      have hAuniv : A ≠ univ := fun h => by simp [h] at hAcne
      have hcut6 : cutWeight (fun u v => 6 * x u v) A = 6 * cutWeight x A := by
        unfold cutWeight crossWeight
        simp_rw [← mul_sum]
      rw [hcut6, sum_const_zero, add_zero]
      linarith [hx.subtour A hAne hAuniv])
    P f (fun e he => by
      rcases he with h0 | hP
      · simp at h0
      · exact hf e hP)
  calc
    (((univ.image f).card - 1 : ℕ) : ℝ) * t
        ≤ (∑ e ∈ P, (6 * x e.1 e.2) / 12) * t := mul_le_mul_of_nonneg_right hdef ht
    _ = ∑ e ∈ P, t * x e.1 e.2 / 2 := by
      rw [sum_mul]
      refine sum_congr rfl fun e _ => by ring

/-- A permutation distribution with off-diagonal marginal `a * x` and pair separation limit `t`
gives a metric tour with cost `(a + 2 * t) * objective c x` or less. -/
theorem tour_of_reliable_factors
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : I, p i = 1)
    (σ : I → Equiv.Perm V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a t : ℝ} (ht : 0 ≤ t)
    (hmarg : ∀ v w, v ≠ w → factorMarginal p σ v w = a * x v w)
    (F : Finset (V × V)) (hF : Connected id F)
    (hsep : ∀ e ∈ F, ∀ f : I → V → V, (∀ i v, f i v = f i (σ i v)) →
      (∑ i, if f i e.1 ≠ f i e.2 then p i else 0) ≤ t)
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (a + 2 * t) * objective c x := by
  exact tour_of_proportional_repair r hp0 hp1 σ hx hmarg
    (pair_completion hx hp0 σ F hF ht hsep) hc h0 htri

/-- Let `x` be a metric optimum with off-diagonal support of `factorMarginal p σ` in `x`.
A tight-cut limit `2 * u` and pair separation limit `t` give a metric tour with cost
`(u + 2 * t) * objective c x` or less. -/
theorem tour_of_tight_pairs
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : I, p i = 1)
    (σ : I → Equiv.Perm V)
    {x c : V → V → ℝ} {u t : ℝ}
    (hx : SubtourFeasible x) (ht : 0 ≤ t)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hsupp : ∀ v w, v ≠ w → x v w = 0 → factorMarginal p σ v w = 0)
    (htight : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      cutWeight x S = 2 → cutWeight (factorMarginal p σ) S ≤ 2 * u)
    (F : Finset (V × V)) (hF : Connected id F)
    (hsep : ∀ e ∈ F, ∀ f : I → V → V, (∀ i v, f i v = f i (σ i v)) →
      (∑ i, if f i e.1 ≠ f i e.2 then p i else 0) ≤ t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (u + 2 * t) * objective c x := by
  exact tour_of_tight_repair r hp0 hp1 σ hx hc h0 htri hmin hsupp htight
    (pair_completion hx hp0 σ F hF ht hsep)

#print axioms pair_completion
#print axioms tour_of_reliable_factors
#print axioms tour_of_tight_pairs

end

end PooledRounding
