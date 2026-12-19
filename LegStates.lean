import LegCuts
import LegAssignment
import LegEnds
import EdgeExtension

/-!
# Leg states with next-block edges

A subtour point has tight suffix cuts along an injective leg.
The leg assignment gives a convex combination of permutations on `Option W`.
An edge extension joins each permutation with a vertex in `Y` from the table `K`.
This joint mixture keeps the left marginal, the `Y` marginal, the leg cost, and the edge cost.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- A subtour point on a tight leg and a right-end table `K` give a joint mixture on
`Equiv.Perm (Option W) × Y`.
The mixture keeps the left marginal, the `Y` marginal, the leg cost, and the table cost. -/
theorem leg_states {Y : Type} [Fintype Y] [DecidableEq Y] {W V : Type} [Fintype W] [LinearOrder W]
    [OrderTop W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2)
    (l r : W → ℝ) (hl : ∀ w, 0 ≤ l w) (hr : ∀ w, 0 ≤ r w)
    (hl1 : ∑ w, l w = 1) (hr1 : ∑ w, r w = 1)
    (hext : ∀ v, l v + r v + (∑ u, x (p v) (p u)) = 2)
    (K : W → Y → ℝ) (hk : ∀ u w, 0 ≤ K u w) (hrow : ∀ u, r u = ∑ w, K u w) :
    ∃ μ : Equiv.Perm (Option W) × Y → ℝ,
      (∀ t, 0 ≤ μ t) ∧ (∑ t, μ t = 1) ∧
      (∀ t, 0 < μ t → ∀ u : W, u ≠ ⊤ → u < (t.1 (some u)).getD ⊤) ∧
      (∀ v, (∑ t, if (t.1 none).getD ⊤ = v then μ t else 0) = l v) ∧
      (∀ w, (∑ t, if t.2 = w then μ t else 0) = ∑ u, K u w) ∧
      (∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∑ t, μ t * (∑ u, c u (legStep t.1 u))) = (1/2 : ℝ) * ∑ u, ∑ v, c u v * x (p u) (p v)) ∧
      (∀ d : W → Y → ℝ, (∑ t, μ t * d ((t.1 (some ⊤)).getD ⊤) t.2) = ∑ u, ∑ w, K u w * d u w) := by
  have hout := leg_outgoing hx p hp ht
  have hin := leg_incoming hx p hp ht l r hext
  obtain ⟨ν, hν0, hν1, hνinc, hνl, hνr, hνedge⟩ :=
    leg_assignment l r (fun u v => x (p u) (p v)) hl hr (fun u v => hx.nonneg (p u) (p v))
      hl1 hr1 hout hin
  let R : Equiv.Perm (Option W) → W := fun σ => (σ (some ⊤)).getD ⊤
  have hm : ∀ u, (∑ σ, if R σ = u then ν σ else 0) = ∑ w, K u w := by
    intro u
    rw [hνr u, hrow u]
  obtain ⟨μ, hμ0, hμrow, hμK⟩ := RailBridge.extend_by_edge ν R K hν0 hk hm
  refine ⟨μ, hμ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [hμrow]
    exact hν1
  · intro t htpos u hu
    have hνpos : 0 < ν t.1 := by
      rw [← hμrow t.1]
      exact lt_of_lt_of_le htpos
        (single_le_sum (fun y _ => hμ0 (t.1, y)) (mem_univ t.2))
    exact hνinc t.1 hνpos u hu
  · intro v
    rw [Fintype.sum_prod_type]
    have hinner (σ : Equiv.Perm (Option W)) :
        (∑ w : Y, if (σ none).getD ⊤ = v then μ (σ, w) else 0) =
          if (σ none).getD ⊤ = v then ν σ else 0 := by
      split_ifs
      · exact hμrow σ
      · simp
    simp_rw [hinner]
    exact hνl v
  · intro w
    rw [Fintype.sum_prod_type]
    have hinner (σ : Equiv.Perm (Option W)) :
        (∑ y : Y, if y = w then μ (σ, y) else 0) = μ (σ, w) := by
      simp
    simp_rw [hinner]
    rw [← sum_fiberwise (univ : Finset (Equiv.Perm (Option W))) R (fun σ => μ (σ, w))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_filter]
    exact hμK u w
  · intro c hcsym hc0
    have hcollapse :
        (∑ t : Equiv.Perm (Option W) × Y, μ t * (∑ u, c u (legStep t.1 u))) =
          ∑ σ : Equiv.Perm (Option W), ν σ * (∑ u, c u (legStep σ u)) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun σ _ => ?_
      dsimp only
      rw [← sum_mul, hμrow σ]
    have hup :
        (∑ σ : Equiv.Perm (Option W), ν σ * (∑ u, c u (legStep σ u))) =
          ∑ u : W, ∑ v : W, if u < v then c u v * x (p u) (p v) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = ⊤
      · subst hu
        simp [legStep, hc0 ⊤]
      · let S : Equiv.Perm (Option W) → W := fun σ => (σ (some u)).getD ⊤
        have hstep (σ : Equiv.Perm (Option W)) : legStep σ u = S σ := by
          simp [legStep, S, hu]
        simp_rw [hstep]
        rw [← sum_fiberwise (univ : Finset (Equiv.Perm (Option W))) S (fun σ => ν σ * c u (S σ))]
        refine sum_congr rfl fun v _ => ?_
        calc
          ∑ σ ∈ univ.filter (fun σ => S σ = v), ν σ * c u (S σ) =
              ∑ σ ∈ univ.filter (fun σ => S σ = v), ν σ * c u v := by
            refine sum_congr rfl fun σ hσ => ?_
            rw [(mem_filter.mp hσ).2]
          _ = (∑ σ ∈ univ.filter (fun σ => S σ = v), ν σ) * c u v := by
            rw [sum_mul]
          _ = (∑ σ, if S σ = v then ν σ else 0) * c u v := by
            rw [sum_filter]
          _ = (if u < v then x (p u) (p v) else 0) * c u v := by
            rw [hνedge u v hu]
          _ = if u < v then c u v * x (p u) (p v) else 0 := by
            split_ifs <;> ring
    have hdown :
        (∑ u : W, ∑ v : W, if v < u then c u v * x (p u) (p v) else 0) =
          ∑ u : W, ∑ v : W, if u < v then c u v * x (p u) (p v) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [hcsym v u, hx.symm (p v) (p u)]
    have htotal :
        (∑ u : W, ∑ v : W, c u v * x (p u) (p v)) =
          (∑ u : W, ∑ v : W, if u < v then c u v * x (p u) (p v) else 0) +
            (∑ u : W, ∑ v : W, if v < u then c u v * x (p u) (p v) else 0) := by
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hc0 u]
      · simp [hgt, not_lt_of_gt hgt]
    rw [hcollapse, hup]
    linarith
  · intro d
    have hcost := RailBridge.extend_by_edge_cost ν R K μ (fun _ => 0) d hμrow hμK
    simpa [R] using hcost

#print axioms leg_states

end TightChain
