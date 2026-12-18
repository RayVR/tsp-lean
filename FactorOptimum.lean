import HalfFactors
import FactorPrice

/-!
# A simple two-factor at the metric bound

The mean of the mixture gives a cost bound for one simple two-factor.
The choice of this two-factor can depend on the metric.
-/

namespace FractionalCuts
open Finset CutObjectives
variable {V : Type} [Fintype V]

theorem minimum_of_mixture {S : Set (V → V → ℝ)} {x : V → V → ℝ}
    (hx : x ∈ convexHull ℝ S) (c : V → V → ℝ) :
    ∃ y ∈ S, objective c y ≤ objective c x := by
  have h : IsLinearMap ℝ (objective c) := by
    constructor
    · intro u v
      rw [objective_comm, objective_comm c u, objective_comm c v]
      exact objective_add c u v
    · intro k u
      rw [objective_comm, objective_comm c u]
      exact objective_mul c u k
  by_contra! hgt
  have hsub : S ⊆ {y | objective c x < objective c y} := fun y hy => hgt y hy
  exact (lt_irrefl (objective c x)) (convexHull_min hsub (convex_halfSpace_gt h _) hx)

end FractionalCuts

namespace FactorGadget
open FractionalCuts

theorem metric_factor {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) (hs : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ y, TwoFactor y ∧ objective c y ≤ 10/9 * objective c x := by
  obtain ⟨y,_,hy,hc⟩ := HalfCuts.factor_metric hx hn
  obtain ⟨z,hz,hb⟩ := minimum_of_mixture hy c
  exact ⟨z,hz,hb.trans (hc c hs ht)⟩

#print axioms metric_factor

/-- The factor of ten ninths is sharp, even if the bound only has to hold at an LP optimum. -/
theorem metric_factor_sharp :
    IsLeast {r : ℝ | ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ c x : V → V → ℝ, (∀ a, c a a = 0) → (∀ a b, a ≠ b → 0 < c a b) →
        (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
        IsLPOptimum c x → ∃ y, TwoFactor y ∧ objective c y ≤ r * objective c x} (10/9) := by
  constructor
  · intro V _ _ hn c x _ _ hs ht hx
    exact metric_factor hx.1 hn c hs ht
  intro r hr
  obtain ⟨h0,hp,hs,ht⟩ := sharp_metric (I := Fin 3)
  obtain ⟨hx,he,_⟩ := HalfCuts.sharp
  obtain ⟨y,hy,hcost⟩ := hr (by decide) _ _ h0 hp hs ht hx
  rw [he] at hcost
  have h := TwoFactor.sharpCost_odd (by decide) hy
  norm_num at h
  linarith

#print axioms metric_factor_sharp
end FactorGadget
