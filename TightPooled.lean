import MetricSplit
import TightPrice
import PooledRounding

/-!
# Metric tours from pooled rounding on tight cuts

An optimum `x` of the subtour LP for a symmetric metric `c` is also an optimum on all
cut-feasible tables.
This gives an objective limit on each supported symmetric matrix `y` from the tight cuts of `x`.

The matrix `pooledMatrix μ σ b` counts the mean edge use and the double repair costs.
Its diagonal is zero. Permutations can include fixed points.
If each tight cut has weight at most `2 * α` in this matrix, a tour costs at most `α * objective c x`.
-/

namespace PooledRounding

open Finset
open scoped BigOperators

noncomputable section

/-- Let `x` have the minimum metric objective on `SubtourFeasible`.
A limit `2 * α` on each tight cut of `x` gives `objective c y ≤ α * objective c x`. -/
theorem objective_le_metric_of_tight_cuts {V : Type*} [Fintype V] [DecidableEq V]
    {x y c : V → V → ℝ} {α : ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hc : ∀ i j, c i j = c j i)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, FractionalCuts.SubtourFeasible w →
      FractionalCuts.objective c x ≤ FractionalCuts.objective c w)
    (hysymm : ∀ i j, y i j = y j i)
    (hsupp : ∀ i j, x i j = 0 → y i j = 0)
    (htight : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      FractionalCuts.cutWeight x A = 2 → FractionalCuts.cutWeight y A ≤ 2 * α) :
    FractionalCuts.objective c y ≤ α * FractionalCuts.objective c x := by
  by_cases hnt : Nontrivial V
  · refine TightPrice.objective_le_of_tight_cuts hx ?_ hysymm hsupp htight
    intro w hwsym hwdiag hwnn hwcut
    obtain ⟨w', hw'feas, _, hw'cost⟩ :=
      FractionalCuts.exists_subtourFeasible_of_cuts hwsym hwdiag hwnn hwcut
    exact (hmin w' hw'feas).trans (hw'cost c hc htri)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hobj_zero : ∀ z : V → V → ℝ, (∀ u, z u u = 0) →
        FractionalCuts.objective c z = 0 := by
      intro z hz
      unfold FractionalCuts.objective
      have hsum : (∑ u : V, ∑ v : V, c u v * z u v) = 0 := by
        refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
        rw [Subsingleton.elim v u, hz u, mul_zero]
      rw [hsum, mul_zero]
    rw [hobj_zero x hx.diag_zero, hobj_zero y (fun u => hsupp u u (hx.diag_zero u)), mul_zero]

/-- Symmetric matrix of a permutation family and ordered charges with zero diagonal. -/
def pooledMatrix {V I : Type} [Fintype I] [DecidableEq V]
    (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ) (v w : V) : ℝ :=
  if v = w then 0 else factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v))

/-- The matrix `pooledMatrix μ σ b` is symmetric. -/
theorem pooledMatrix_symm {V I : Type} [Fintype I] [DecidableEq V]
    (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ) (v w : V) :
    pooledMatrix μ σ b v w = pooledMatrix μ σ b w v := by
  unfold pooledMatrix
  by_cases hvw : v = w
  · subst hvw
    simp
  · have hwv : w ≠ v := Ne.symm hvw
    simp [hvw, hwv, factorMarginal_symm, add_comm]

/-- For a zero-diagonal symmetric cost `c`, `objective c (pooledMatrix μ σ b)` is equal to the
pooled charge cost. -/
theorem objective_pooledMatrix_eq {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ)
    {c : V → V → ℝ} (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0) :
    FractionalCuts.objective c (pooledMatrix μ σ b) =
      FractionalCuts.objective c (factorMarginal μ σ) +
        2 * ∑ e : V × V, b e * c e.1 e.2 := by
  unfold FractionalCuts.objective pooledMatrix
  rw [Fintype.sum_prod_type]
  have hdiag :
      (∑ v : V, ∑ w : V,
        c v w * (if v = w then 0 else factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v)))) =
      ∑ v : V, ∑ w : V,
        c v w * (factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v))) := by
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    by_cases hvw : v = w
    · subst hvw
      simp [h0 v]
    · simp [hvw]
  have hswap :
      (∑ v : V, ∑ w : V, c v w * b (w, v)) = ∑ v : V, ∑ w : V, b (v, w) * c v w := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [hc w v, mul_comm]
  have hsplit :
      (∑ v : V, ∑ w : V,
        c v w * (factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v)))) =
      (∑ v : V, ∑ w : V, c v w * factorMarginal μ σ v w) +
        2 * (∑ v : V, ∑ w : V, b (v, w) * c v w) +
        2 * (∑ v : V, ∑ w : V, c v w * b (w, v)) := by
    have hterm : ∀ v w : V,
        c v w * (factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v))) =
          c v w * factorMarginal μ σ v w + 2 * (b (v, w) * c v w) +
            2 * (c v w * b (w, v)) := by
      intro v w
      ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
  rw [hdiag, hsplit, hswap]
  ring

/-- Tight-cut pooled rounding theorem for a `SubtourFeasible` metric optimum `x`.
Permutations `σ` can include fixed points.
A limit `2 * α` on each tight cut of `x` gives a metric tour with cost `α * objective c x` or
less. -/
theorem tour_of_pooled_tight_cuts
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm V)
    {b : V × V → ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : V × V → V × V))
      (fun i => factorEdges (σ i)) μ b)
    {x c : V → V → ℝ} {α : ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hmin : ∀ w : V → V → ℝ, FractionalCuts.SubtourFeasible w →
      FractionalCuts.objective c x ≤ FractionalCuts.objective c w)
    (hsupp : ∀ v w, x v w = 0 → pooledMatrix μ σ b v w = 0)
    (htight : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      FractionalCuts.cutWeight x S = 2 →
      FractionalCuts.cutWeight (pooledMatrix μ σ b) S ≤ 2 * α) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ α * FractionalCuts.objective c x := by
  obtain ⟨l, hl, hcost⟩ := tour_of_pooled_charges r hμ0 hμ1 σ hpb hc h0 htri
  have hobj := objective_pooledMatrix_eq μ σ b hc h0
  have hbound :=
    objective_le_metric_of_tight_cuts hx hc htri hmin (pooledMatrix_symm μ σ b) hsupp htight
  exact ⟨l, hl, by linarith⟩

/-- Each repair price on the diagonal is zero. The result permits fixed points for arbitrary tables `x`. -/
theorem tour_of_free_marginal_offdiag
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm V)
    {x : V → V → ℝ} {α : ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : V × V → V × V))
      (fun i => factorEdges (σ i))
      μ
      (fun e : V × V =>
        if e.1 = e.2 then 0 else (α * x e.1 e.2 - factorMarginal μ σ e.1 e.2) / 4))
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ α * FractionalCuts.objective c x := by
  obtain ⟨l, hl, hcost⟩ := tour_of_pooled_charges r hμ0 hμ1 σ hpb hc h0 htri
  refine ⟨l, hl, hcost.trans_eq ?_⟩
  rw [objective_pooled_charges_eq]
  unfold FractionalCuts.objective
  have hsum :
      (∑ v : V, ∑ w : V,
        c v w * (factorMarginal μ σ v w +
          4 * (if v = w then 0 else (α * x v w - factorMarginal μ σ v w) / 4))) =
      α * ∑ v : V, ∑ w : V, c v w * x v w := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases hvw : v = w
    · subst hvw
      simp [h0 v]
    · simp [hvw]
      ring
  rw [hsum]
  ring

#print axioms objective_le_metric_of_tight_cuts
#print axioms tour_of_pooled_tight_cuts
#print axioms tour_of_free_marginal_offdiag

end

end PooledRounding
