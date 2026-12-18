import MetricDetours
import MetricMaximum
import OptimalFace

/-!
# Tight turns at a maximum ratio

For a fixed subtour point, one turn table gives a distribution of optimal tours.
Each positive turn is a tight triangle. Each center has the same total weight.
-/

namespace FractionalCuts

open Finset TourHull TSPRealTours CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A strict gap gives a normalized maximum and a single distribution of
minimum-cost tours. All turns in its representation have zero slack. -/
theorem tight_turns_of_gap (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (d : V → V → ℝ) (hd0 : ∀ a, d a a = 0) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b e, d a e ≤ d a b + d b e)
    (ρ : ℝ) (hgap : ∀ l, IsTour r l → ρ * objective d x < pathCost d r l r) :
    ∃ (c : V → V → ℝ) (t : ℝ) (T : V → V → V → ℝ),
      (∀ a, c a a = 0) ∧ (∀ a b, c a b = c b a) ∧
      (∀ a b e, c a e ≤ c a b + c b e) ∧
      objective c x = 1 ∧ ρ < t ∧
      (∀ z ∈ points r, t ≤ objective c z) ∧
      (∀ v a b, 0 ≤ T v a b) ∧ (∀ v a b, T v a b = T v b a) ∧
      (∀ v a, T v a a = 0) ∧ (∀ v a, T v v a = 0) ∧
      (∀ v, ∑ a, used T v a = 2 * (t - 1)) ∧
      (∀ v a b, 0 < T v a b → c v a + c v b = c a b) ∧
      residual (fun i j => t * x i j) T ∈
        convexHull ℝ {z | z ∈ points r ∧ objective c z = t} := by
  have hdn (a b : V) : 0 ≤ d a b := by
    have h := hdt a b a
    rw [hd0, hds b a] at h
    linarith
  obtain ⟨c, t, hc0, hcs, _, hct, hcx, ht, hlow, _, hall⟩ :=
    metric_maximum hn r hx d hd0 hds hdn hdt ρ hgap
  obtain ⟨T, hp, hs, hd, hz, hm, hy⟩ := (metric_detours_iff hn r hx t).mp hall
  have he := residual_slack (x := fun i j => t * x i j) c hcs hs
  rw [objective_comm c _, objective_mul, objective_comm x c, hcx, mul_one] at he
  have hnon := payment_slack_nonneg c hcs hct hp
  obtain ⟨heq, hface⟩ := mem_optimal_face hy c t hlow (by linarith only [he, hnon])
  have htight := (payment_slack_zero_iff c hcs hct hp).mp (by linarith only [heq, he])
  exact ⟨c, t, T, hc0, hcs, hct, hcx, ht, hlow, hp, hs, hd, hz, hm, htight, hface⟩

#print axioms tight_turns_of_gap

end
end FractionalCuts
