import TightPooled

/-!
# Repair costs proportional to a subtour point

Each ordered pair has repair capacity `t * x i j / 2`.
After duplication, the total charge on each undirected pair is `2 * t * x i j`.
-/

namespace PooledRounding

open Finset FractionalCuts TSPRealTours RailBridge

/-- The first factor has marginal `a * x` outside the diagonal. -/
theorem tour_of_proportional_repair
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : I, p i = 1)
    (σ : I → Equiv.Perm V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a t : ℝ}
    (hmarg : ∀ v w, v ≠ w → factorMarginal p σ v w = a * x v w)
    (hpb : PartitionBounds (fun _ : I => (id : V × V → V × V))
      (fun i => factorEdges (σ i)) p (fun e => t * x e.1 e.2 / 2))
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (a + 2 * t) * objective c x := by
  have hb : (fun e : V × V => t * x e.1 e.2 / 2) =
      (fun e : V × V =>
        if e.1 = e.2 then 0 else ((a + 2 * t) * x e.1 e.2 - factorMarginal p σ e.1 e.2) / 4) := by
    funext e
    by_cases h : e.1 = e.2
    · simp [h, hx.diag_zero]
    · simp [h, hmarg e.1 e.2 h]
      ring
  rw [hb] at hpb
  exact tour_of_free_marginal_offdiag r hp0 hp1 σ hpb hc h0 htri

/-- On an optimal point, the bound needs only the support and the tight cuts. -/
theorem tour_of_tight_repair
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : I, p i = 1)
    (σ : I → Equiv.Perm V)
    {x c : V → V → ℝ} {u t : ℝ}
    (hx : SubtourFeasible x)
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (hsupp : ∀ v w, v ≠ w → x v w = 0 → factorMarginal p σ v w = 0)
    (htight : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      cutWeight x S = 2 → cutWeight (factorMarginal p σ) S ≤ 2 * u)
    (hpb : PartitionBounds (fun _ : I => (id : V × V → V × V))
      (fun i => factorEdges (σ i)) p (fun e => t * x e.1 e.2 / 2)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (u + 2 * t) * objective c x := by
  refine tour_of_pooled_tight_cuts r hp0 hp1 σ hpb
    hx hc h0 htri hmin ?_ ?_
  · intro v w hx0
    unfold pooledMatrix
    by_cases hvw : v = w
    · simp [hvw]
    · simp [hvw, hsupp v w hvw hx0, hx0, hx.symm w v]
  · intro S hSne hSuniv hS
    have hcut :
        cutWeight (pooledMatrix p σ fun e => t * x e.1 e.2 / 2) S =
          cutWeight (factorMarginal p σ) S + 2 * t * cutWeight x S := by
      unfold cutWeight crossWeight pooledMatrix
      simp_rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
      have hne : v ≠ w := fun h => (mem_compl.mp hw) (h ▸ hv)
      simp only [hne, ↓reduceIte, hx.symm w v]
      ring
    rw [hcut, hS]
    linarith [htight S hSne hSuniv hS]

#print axioms tour_of_proportional_repair
#print axioms tour_of_tight_repair

end PooledRounding
