import MetricCliqueTrees
import ChainCuts
import ChainIncidence

/-!
# Sharp metric bounds for clique trees

A chain with h handles has 2h+1 teeth. Its metric is the sum of the cut
indicators. The subtour optimum is 7h+2. For a maximum of h handles,
the clique tree optimum is 8h+2.
-/

namespace CliqueChain
open Finset FractionalCuts CutObjectives
noncomputable section

variable {h : ℕ}

/-- The chain itself gives a lower bound on the cost after all its cuts. -/
theorem chain_lower (hh : 1 ≤ h) {P : ℕ → ℕ → Prop} (hp : P h (2*h+1))
    {y : City h → City h → ℝ} (hy : TreeFeasible P y) :
    8 * (h : ℝ) + 2 ≤ objective price y := by
  have hm := hy.2 (handles h) (teeth h) (incidence hh) (by
    rw [handles_card,teeth_card]; exact hp)
  rw [handles_card,teeth_card,handles,teeth,
    sum_image handle_injective.injOn,sum_image tooth_injective.injOn] at hm
  push_cast at hm
  unfold price
  rw [objective_add,objective_sum,objective_sum]
  simp only [objective_delta hy.1.symm]
  linarith

/-- The two minima are attained on the same metric for each positive handle count. -/
theorem metric_cliques_sharp (hh : 1 ≤ h) :
    let c := price (h := h)
    IsLPOptimum c point ∧ objective c point = 7 * (h : ℝ) + 2 ∧
    IsLeast {p : ℝ | ∃ y, TreeFeasible (fun k _ => k ≤ h) y ∧ objective c y = p}
      (8 * (h : ℝ) + 2) := by
  have hx : SubtourFeasible (point (h := h)) :=
    ⟨point_symm,point_diag,point_nonneg,point_degree hh,chain_cuts hh⟩
  have he := chain_price hh (point_rows hh)
  have hs := (price_metric h).2.2
  have ha : (1 + (h : ℝ) / (7*h+2)) * (7*h+2) = 8*h+2 := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  have hb : 0 < 1 + (h : ℝ) / (7*h+2) := by positivity
  refine ⟨⟨hx,?_⟩,he,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hcost⟩ := metric_cliques_bounded h hs.1 hs.2 hz
    rw [he]
    apply le_of_mul_le_mul_left _ hb
    rw [ha]
    exact (chain_lower hh le_rfl hy).trans hcost
  · obtain ⟨y,hy,hcost⟩ := metric_cliques_bounded h hs.1 hs.2 hx
    rw [he,ha] at hcost
    exact ⟨y,hy,le_antisymm hcost (chain_lower hh le_rfl hy)⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact chain_lower hh le_rfl hy

/-- No cost factor below eight sevenths works for all metric instances. -/
theorem cliques_approach {r : ℝ} (hr : r < 8/7) :
    ∃ h : ℕ, 1 ≤ h ∧ IsLPOptimum (price (h := h)) point ∧
      ∀ y : City h → City h → ℝ, TreeFeasible (fun _ _ => True) y →
        r * objective (price (h := h)) point < objective price y := by
  have hp : 0 < 8-7*r := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*r-2)/(8-7*r))
  let h := k+1
  have hh : 1 ≤ h := by omega
  obtain ⟨ho,he,_⟩ := metric_cliques_sharp hh
  refine ⟨h,hh,ho,fun y hy => ?_⟩
  rw [he]
  apply lt_of_lt_of_le _ (chain_lower hh trivial hy)
  have ht : (2*r-2)/(8-7*r) < (h : ℝ) := hk.trans_le (by exact_mod_cast Nat.le_succ k)
  linarith [(div_lt_iff₀ hp).mp ht]

#print axioms metric_cliques_sharp
#print axioms cliques_approach
end
end CliqueChain
