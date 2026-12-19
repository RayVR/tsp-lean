import HalfDegree
import RootedMetric

/-!
# From local rules to a metric bound for half-integral points

The four incidences at the root have coefficient one half.
The root with maximum incident price gives a uniform improvement for each finite order.
-/
namespace CutParityLaw

open Finset RailBridge FractionalCuts TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x : V → V → ℝ}

/-- A rule at each required block size suffices. The bound includes the mean root price. -/
theorem half_integral_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (hr : DegreeRules x)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  obtain ⟨E,_,g,rfl,hl,ha⟩ := orders_at_all_roots hx hh hr
  obtain ⟨o,ho⟩ := exists_root_price g c hl hsym
  obtain ⟨l,htour,hm⟩ := (ha o).rooted_four_thirds g hl o r c hsym hz ht
  refine ⟨l,htour,hm.trans ?_⟩
  calc
    _ ≤ (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * (4 * objective c (graphPoint 4 g) / Fintype.card V) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ho (by norm_num)) _
    _ = _ := by ring

/-- A violation gives a tight quotient and a port assignment with no rule. -/
theorem obstruction_of_gap (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ l, IsTour r l →
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x < pathCost c r l r) :
    ∃ (T : Finset V) (P : Finpartition T), TightQuotient x P ∧
      ∃ (B : Type) (_ : Fintype B) (u : Fin 4 → P.parts × Fin 4)
        (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)), Obstruction u e := by
  by_contra hn
  have hr : DegreeRules x := fun {T} P hp {B} inst u e h =>
    hn ⟨T,P,hp,B,inst,u,e,h⟩
  obtain ⟨l,hl,hc⟩ := half_integral_ratio hx hh hr r c hsym hz ht
  exact (not_le_of_gt (hgap l hl)) hc

#print axioms half_integral_ratio
#print axioms obstruction_of_gap

end
end CutParityLaw
