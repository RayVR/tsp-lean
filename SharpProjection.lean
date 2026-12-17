import SharpIntersection
import HalfProjection
import HalfRounding

/-!
# A sharp factor with half-integral cuts

One symmetric tensor works for each metric on the vertex set.
The edge projection satisfies all path, comb, clique tree and crown
inequalities. It also satisfies graph inequalities with three or more
groups and each half-integral cut from the internal-edge rows.
-/

namespace FractionalCuts
open HalfCuts
noncomputable section

/-- Each projected point has the stated guarantees on the same edge weights. -/
theorem projected_metric {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ U, TripleWeights U ∧ JointFeasible 3 (used U) ∧ GraphTours.Strengthened 3 (used U) ∧
      (∀ (L : List (Finset V)) (h : V → ℕ) (b : ℕ), (∀ S ∈ L, large S) →
        objective (fun a d => ((coeff L h b a d / 2 : ℕ) : ℝ)) (used U) ≤
          ((rhs L h b / 2 : ℕ) : ℝ)) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
        objective c (used U) ≤ 4/3 * objective c x := by
  obtain ⟨U,hu,hc⟩ := triple_projection hx hn
  exact ⟨U,hu,hu.joint,hu.graphs le_rfl,(rounded_iff hu.feasible).mp (projected hu hn),hc⟩

/-- The factors that suffice for all strict metrics and all subtour optima. -/
def projectedFactors : Set ℝ :=
  {r | ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ c x : V → V → ℝ,
    (∀ v, c v v = 0) → (∀ a b, a ≠ b → 0 < c a b) →
    (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
    IsLPOptimum c x → ∃ y, JointFeasible 3 y ∧ GraphTours.Strengthened 3 y ∧
      HalfCuts.Feasible y ∧ objective c y ≤ r * objective c x}

/-- The lower bound holds for the path inequalities alone. -/
theorem projected_sharp : IsLeast projectedFactors (4/3) := by
  constructor
  · intro V _ _ hn c x _ _ hs ht hx
    obtain ⟨U,hu,hc⟩ := triple_projection hx.1 hn
    exact ⟨used U,hu.joint,hu.graphs le_rfl,projected hu hn,hc c hs ht⟩
  intro r hr
  apply le_of_not_gt
  intro hlt
  obtain ⟨p,hp,hx,hbound⟩ := RegularPaths.paths_approach (k := 3) (r := r)
    le_rfl (by decide) (by norm_num; linarith)
  obtain ⟨h0,hpos,hs,ht⟩ := RegularPaths.price_metric (k := 3) hp
  have hn : 3 ≤ Fintype.card (RegularPaths.City 3 p) := by
    simp [RegularPaths.City]
  obtain ⟨y,hy,_,_,hc⟩ := hr hn _ _ h0 hpos hs ht hx
  exact not_lt_of_ge hc (hbound y hy.2.1)

#print axioms projected_metric
#print axioms projected_sharp
end
end FractionalCuts
