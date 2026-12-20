import PartialCycles

/-!
# Metric tours from cycle cut residuals

Subtract the mean incidence of each edge from its budget.
The residual must be nonnegative on each edge.
Each cut needs a residual of four times the probability that the cycle misses a specified side.
Test each of the two sides.
-/

namespace PooledRounding

open Finset FractionalCuts TSPRealTours RailBridge

variable {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    {x c : V → V → ℝ} {p : I → ℝ} {σ : I → Equiv.Perm V} {ρ : ℝ}

/-- An off-diagonal marginal bound and a cut residual bound give a tour of cost `ρ * objective c x` or less. -/
theorem tour_of_cycle_residual (r : V) (hx : SubtourFeasible x)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hσ : ∀ s, (σ s).IsCycle)
    (hM : ∀ i j, i ≠ j → factorMarginal p σ i j ≤ ρ * x i j)
    (hcut : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight (factorMarginal p σ) A +
        4 * (∑ s, if Disjoint A (σ s).support then p s else 0) ≤
        ρ * cutWeight x A)
    (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x := by
  let b : V × V → ℝ := fun e =>
    if e.1 = e.2 then 0 else (ρ * x e.1 e.2 - factorMarginal p σ e.1 e.2) / 4
  have hpb : PartitionBounds (fun _ : I => (id : V × V → V × V))
      (fun s => factorEdges (σ s)) p b := by
    refine partition_of_misses
      (id : V × V → V × V) (fun s => (σ s).support) p b
      (fun e => by
        dsimp only [b]
        by_cases he : e.1 = e.2
        · simp [he]
        · simp only [he, ↓reduceIte]
          exact div_nonneg (sub_nonneg.mpr (hM e.1 e.2 he)) (by norm_num))
      (fun _ => 0)
      (by
        rw [sum_const_zero]
        exact sum_nonneg fun s _ => by split_ifs; exacts [hp s, le_rfl])
      ?_ (fun s => factorEdges (σ s)) hp
      (fun s f hf => cycle_labels (σ s) (hσ s) f hf)
    intro A hA hAc
    have hAuniv : A ≠ univ := fun h => by simp [h] at hAc
    let R : V → V → ℝ := fun i j => ρ * x i j - factorMarginal p σ i j
    have hRsymm : ∀ i j, R i j = R j i := fun i j => by
      simp only [R, hx.symm i j, factorMarginal_symm p σ i j]
    have hb_sum :
        (∑ e : V × V, if (id e).1 ∈ A ↔ (id e).2 ∈ A then 0 else b e) =
          cutWeight R A / 2 := by
      have hcap := ordered_capacity R hRsymm (1 / 2) A
      have hcongr :
          (∑ e : V × V, if (id e).1 ∈ A ↔ (id e).2 ∈ A then 0 else b e) =
            ∑ e : V × V, if e.1 ∈ A ↔ e.2 ∈ A then 0 else (1 / 2 : ℝ) * R e.1 e.2 / 2 := by
        refine sum_congr rfl fun e _ => ?_
        dsimp only [id, b, R]
        by_cases hiff : e.1 ∈ A ↔ e.2 ∈ A
        · simp [hiff]
        · have hne : e.1 ≠ e.2 := fun heq => hiff (by simp [heq])
          simp only [hiff, ↓reduceIte, hne]
          ring
      rw [hcongr, hcap]
      ring
    have hRcut : cutWeight R A = ρ * cutWeight x A - cutWeight (factorMarginal p σ) A := by
      unfold cutWeight crossWeight
      simp only [R, sum_sub_distrib, ← mul_sum]
    have hAcut := hcut A hA hAuniv
    rw [hb_sum, hRcut, sum_const_zero, add_zero]
    linarith
  exact tour_of_free_marginal_offdiag r hp hp1 σ hpb hc h0 ht

#print axioms tour_of_cycle_residual

end PooledRounding
