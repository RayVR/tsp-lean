import LaminarPrices
import TightPooled
import SubtourVertex

/-!
# Metric tours from laminar tight-cut repair

An optimum `x` of the subtour LP for a symmetric metric `c` has positive prices on a laminar
family `L` of tight cuts.
No cut in `L` contains the root vertex `r`.
For each symmetric matrix `y` supported on `x`, `objective c y` is equal to
`∑ S ∈ L, p S * cutWeight y S`.
The value `objective c x` is equal to two times the sum of these prices.
Thus a limit `2 * α` on each cut in `L` gives `objective c y ≤ α * objective c x`.

A laminar law gives a distribution of permutations and ordered charges for each laminar family `L`
of tight cuts that exclude `r`.
Permutations can include fixed points.
The matrix `pooledMatrix` has support in `x` and cut weight `2 * α` or less on
`L`.
At an optimum `x`, this law gives a metric tour with cost `α * objective c x` or less.
Compactness of `SubtourFeasible` gives this tour limit for all feasible points `x`.
The same implication applies at `α = 4 / 3` and cut limit `8 / 3`.
-/

namespace TightPrice

open Finset FractionalCuts CutObjectives
open scoped BigOperators

/-- An optimum `x` of the subtour LP for a symmetric metric `c` has a laminar family `L` of
tight cuts.
Each cut in `L` does not contain `r` and has a positive price `p S`.
The value `objective c x` is equal to two times the sum of `p` over `L`.
For each symmetric matrix `y` supported on `x`, `objective c y` is equal to
`∑ S ∈ L, p S * cutWeight y S`. -/
theorem exists_laminar_price_objective
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hc : ∀ i j, c i j = c j i)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (r : V) :
    ∃ (L : Finset (Finset V)) (p : Finset V → ℝ),
      (∀ S ∈ L, 0 < p S) ∧
      (∀ S ∈ L, IsTightCut x S ∧ r ∉ S) ∧
      (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      objective c x = 2 * ∑ S ∈ L, p S ∧
      ∀ y : V → V → ℝ,
        (∀ i j, y i j = y j i) →
        (∀ i j, x i j = 0 → y i j = 0) →
        objective c y = ∑ S ∈ L, p S * cutWeight y S := by
  classical
  obtain ⟨p, hp_nonneg, hp_tight, hp_rep, hp_lam⟩ := exists_laminar_prices hx hc htri hmin r
  let L : Finset (Finset V) := univ.filter fun S => 0 < p S
  have hL_pos : ∀ S ∈ L, 0 < p S := fun S hS => (mem_filter.mp hS).2
  have hL_tight : ∀ S ∈ L, IsTightCut x S ∧ r ∉ S := fun S hS => hp_tight S (hL_pos S hS)
  have hL_lam : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
    fun A hA B hB => hp_lam A B (hL_pos A hA) (hL_pos B hB)
  have hobj : ∀ y : V → V → ℝ,
      (∀ i j, y i j = y j i) →
      (∀ i j, x i j = 0 → y i j = 0) →
      objective c y = ∑ S ∈ L, p S * cutWeight y S := by
    intro y hysymm hsupp
    have hpoint : objective c y = objective (fun i j => ∑ S ∈ L, p S * delta S i j) y := by
      unfold objective
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hx0 : x i j = 0
      · simp [hsupp i j hx0]
      · rw [hp_rep i j hx0]
        congr 1
        refine (sum_subset (subset_univ L) ?_).symm
        intro S _ hSL
        have hp0 : p S = 0 :=
          le_antisymm (not_lt.mp fun hpos => hSL (mem_filter.mpr ⟨mem_univ S, hpos⟩))
            (hp_nonneg S)
        simp [hp0]
    rw [hpoint, objective_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [objective_mul, objective_delta hysymm S]
  have hobj_x : objective c x = 2 * ∑ S ∈ L, p S := by
    rw [hobj x hx.symm (fun _ _ h => h), mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [(hL_tight S hS).1.2.2]
    ring
  exact ⟨L, p, hL_pos, hL_tight, hL_lam, hobj_x, hobj⟩

/-- An optimum `x` of the subtour LP for a symmetric metric `c` has a laminar family `L` of
tight cuts that exclude `r`.
For each symmetric matrix `y` supported on `x`, a limit `2 * α` on each cut in `L` gives
`objective c y ≤ α * objective c x`. -/
theorem exists_laminar_cut_bound
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hc : ∀ i j, c i j = c j i)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (r : V) :
    ∃ L : Finset (Finset V),
      (∀ S ∈ L, IsTightCut x S ∧ r ∉ S) ∧
      (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      ∀ (α : ℝ) (y : V → V → ℝ),
        (∀ i j, y i j = y j i) →
        (∀ i j, x i j = 0 → y i j = 0) →
        (∀ S ∈ L, cutWeight y S ≤ 2 * α) →
        objective c y ≤ α * objective c x := by
  obtain ⟨L, p, hL_pos, hL_tight, hL_lam, hobj_x, hobj⟩ :=
    exists_laminar_price_objective hx hc htri hmin r
  refine ⟨L, hL_tight, hL_lam, ?_⟩
  intro α y hysymm hsupp hcap
  rw [hobj y hysymm hsupp, hobj_x]
  calc
    (∑ S ∈ L, p S * cutWeight y S)
        ≤ ∑ S ∈ L, p S * (2 * α) :=
      sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hcap S hS) (hL_pos S hS).le
    _ = α * (2 * ∑ S ∈ L, p S) := by
      rw [← sum_mul]
      ring

/-- Metric tour limit at a `SubtourFeasible` optimum `x` from pooled rounding on each laminar
family `L`.
Each laminar family `L` of tight cuts that exclude `r` can use a different distribution of permutations
and ordered charges.
Permutations can include fixed points.
The matrix `pooledMatrix` has support in `x` and cut weight `2 * α` or less on
`L`. -/
theorem tour_of_laminar_pooled_optimum
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) {x c : V → V → ℝ} {α : ℝ}
    (hx : SubtourFeasible x)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hlaw : ∀ L : Finset (Finset V),
      (∀ S ∈ L, IsTightCut x S ∧ r ∉ S) →
      (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ),
        (∀ i, 0 ≤ μ i) ∧
        (∑ i : I, μ i = 1) ∧
        RailBridge.PartitionBounds
          (fun _ : I => (id : V × V → V × V))
          (fun i => PooledRounding.factorEdges (σ i)) μ b ∧
        (∀ v w, x v w = 0 → PooledRounding.pooledMatrix μ σ b v w = 0) ∧
        (∀ S ∈ L, cutWeight (PooledRounding.pooledMatrix μ σ b) S ≤ 2 * α)) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ α * objective c x := by
  obtain ⟨L, hL_tight, hL_lam, hL_bound⟩ := exists_laminar_cut_bound hx hc htri hmin r
  obtain ⟨I, _, μ, σ, b, hμ0, hμ1, hpb, hsupp, hcap⟩ := hlaw L hL_tight hL_lam
  obtain ⟨l, hl, hcost⟩ := PooledRounding.tour_of_pooled_charges r hμ0 hμ1 σ hpb hc h0 htri
  have hobj := PooledRounding.objective_pooledMatrix_eq μ σ b hc h0
  have hle := hL_bound α (PooledRounding.pooledMatrix μ σ b)
    (PooledRounding.pooledMatrix_symm μ σ b) hsupp hcap
  exact ⟨l, hl, by linarith⟩

/-- Metric tour limit for each `SubtourFeasible` point `x` from pooled rounding on laminar families
of tight cuts.
The proof uses a minimum-cost point of `SubtourFeasible` for `c` and applies
`tour_of_laminar_pooled_optimum`. -/
theorem tour_of_laminar_pooled_law
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) {α : ℝ} (hα : 0 ≤ α)
    (hlaw : ∀ x' : V → V → ℝ, SubtourFeasible x' →
      ∀ L : Finset (Finset V),
        (∀ S ∈ L, IsTightCut x' S ∧ r ∉ S) →
        (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
        ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ),
          (∀ i, 0 ≤ μ i) ∧
          (∑ i : I, μ i = 1) ∧
          RailBridge.PartitionBounds
            (fun _ : I => (id : V × V → V × V))
            (fun i => PooledRounding.factorEdges (σ i)) μ b ∧
          (∀ v w, x' v w = 0 → PooledRounding.pooledMatrix μ σ b v w = 0) ∧
          (∀ S ∈ L, cutWeight (PooledRounding.pooledMatrix μ σ b) S ≤ 2 * α))
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ α * objective c x := by
  have hcont : Continuous (fun w : V → V → ℝ => objective c w) := by
    unfold objective
    exact continuous_const.mul <|
      continuous_finset_sum Finset.univ fun u _ =>
        continuous_finset_sum Finset.univ fun v _ =>
          continuous_const.mul ((continuous_apply v).comp (continuous_apply u))
  obtain ⟨x₀, hx₀, hmin⟩ :=
    isCompact_subtourFeasible.exists_isMinOn ⟨x, hx⟩ hcont.continuousOn
  obtain ⟨l, hl, hcost⟩ :=
    tour_of_laminar_pooled_optimum r hx₀ hc h0 htri (fun w hw => hmin hw) (hlaw x₀ hx₀)
  exact ⟨l, hl, hcost.trans (mul_le_mul_of_nonneg_left (hmin hx) hα)⟩

/-- Direct `4 / 3` metric tour theorem for each `SubtourFeasible` point `x`.
Each feasible point `x'` and each laminar family `L` of tight cuts that exclude `r` need one pooled
witness.
This witness has support in `x'` and cut weight `8 / 3` or less on `L`. -/
theorem tour_four_thirds_of_laminar_pooled_law
    {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V)
    (hlaw : ∀ x' : V → V → ℝ, SubtourFeasible x' →
      ∀ L : Finset (Finset V),
        (∀ S ∈ L, IsTightCut x' S ∧ r ∉ S) →
        (∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
        ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ),
          (∀ i, 0 ≤ μ i) ∧
          (∑ i : I, μ i = 1) ∧
          RailBridge.PartitionBounds
            (fun _ : I => (id : V × V → V × V))
            (fun i => PooledRounding.factorEdges (σ i)) μ b ∧
          (∀ v w, x' v w = 0 → PooledRounding.pooledMatrix μ σ b v w = 0) ∧
          (∀ S ∈ L, cutWeight (PooledRounding.pooledMatrix μ σ b) S ≤ 8 / 3))
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  refine tour_of_laminar_pooled_law r (α := 4 / 3) (by norm_num) ?_ hx hc h0 htri
  intro x' hx' L hL_tight hL_lam
  obtain ⟨I, instI, μ, σ, b, hμ0, hμ1, hpb, hsupp, hcap⟩ := hlaw x' hx' L hL_tight hL_lam
  refine ⟨I, instI, μ, σ, b, hμ0, hμ1, hpb, hsupp, fun S hS => ?_⟩
  linarith [hcap S hS]

#print axioms exists_laminar_price_objective
#print axioms exists_laminar_cut_bound
#print axioms tour_of_laminar_pooled_optimum
#print axioms tour_of_laminar_pooled_law
#print axioms tour_four_thirds_of_laminar_pooled_law

end TightPrice
