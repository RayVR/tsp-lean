import SharpIntersection
import TripleFactors
import ThirdsObstruction
import Sevenths

/-!
# A sharp factor with cuts of denominators two through seven

One symmetric tensor works for each metric on the vertex set.
The edge projection satisfies all path, comb, clique tree and crown
inequalities. It also satisfies graph inequalities with three or more
groups and all cuts of denominators two through seven. One mixture of simple
two-factors gives the projected edge weights.
-/

namespace FractionalCuts
open HalfCuts FactorGadget
noncomputable section

/-- Each projected point has the stated guarantees on the same edge weights. -/
theorem projected_metric {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ U, TripleWeights U ∧ JointFeasible 3 (used U) ∧ GraphTours.Strengthened 3 (used U) ∧
      Denominator 2 (used U) ∧ Denominator 3 (used U) ∧ Denominator 4 (used U) ∧
      Denominator 5 (used U) ∧ Denominator 6 (used U) ∧ Denominator 7 (used U) ∧
      used U ∈ convexHull ℝ {y | TwoFactor y} ∧
      (4 ≤ Fintype.card V → ∀ a b, used U a b ≤ 2/3) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
        objective c (used U) ≤ 4/3 * objective c x := by
  obtain ⟨U,hu,hj,hh,hf,he,hc⟩ := factor_projection hx hn
  exact ⟨U,hu,hj,hu.graphs le_rfl,(rounded_iff hu.feasible).mp hh,thirds hu hn,quarters hu hn,
    fifths hu hn,sixths hu hn,sevenths hu hn,hf,he,hc⟩

/-- The factors that suffice for all strict metrics and all subtour optima. -/
def projectedFactors : Set ℝ :=
  {r | ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ c x : V → V → ℝ,
    (∀ v, c v v = 0) → (∀ a b, a ≠ b → 0 < c a b) →
    (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
    IsLPOptimum c x → ∃ y, JointFeasible 3 y ∧ GraphTours.Strengthened 3 y ∧
      Denominator 2 y ∧ Denominator 3 y ∧ Denominator 4 y ∧ Denominator 5 y ∧ Denominator 6 y ∧ Denominator 7 y ∧
      y ∈ convexHull ℝ {z | TwoFactor z} ∧
      objective c y ≤ r * objective c x}

/-- The path constraints give the lower bound. -/
theorem projected_sharp : IsLeast projectedFactors (4/3) := by
  constructor
  · intro V _ _ hn c x _ _ hs ht hx
    obtain ⟨U,_,hj,hg,h₂,h₃,h₄,h₅,h₆,h₇,hf,_,hc⟩ := projected_metric hx.1 hn
    exact ⟨used U,hj,hg,h₂,h₃,h₄,h₅,h₆,h₇,hf,hc c hs ht⟩
  intro r hr
  apply le_of_not_gt
  intro hlt
  obtain ⟨p,hp,hx,hbound⟩ := RegularPaths.paths_approach (k := 3) (r := r)
    le_rfl (by decide) (by norm_num; linarith)
  obtain ⟨h0,hpos,hs,ht⟩ := RegularPaths.price_metric (k := 3) hp
  have hn : 3 ≤ Fintype.card (RegularPaths.City 3 p) := by
    simp [RegularPaths.City]
  obtain ⟨y,hy,_,_,_,_,_,_,_,_,hc⟩ := hr hn _ _ h0 hpos hs ht hx
  exact not_lt_of_ge hc (hbound y hy.2.1)

#print axioms projected_metric
#print axioms projected_sharp
end
end FractionalCuts
