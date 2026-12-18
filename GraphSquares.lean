import ClusterTour
import ClusterOrder

/-!
# One square cap for each edge of a connected graph

Each end of an edge has two marks. Each vertex has a cyclic order on its marks.
A square uses the four marks of an edge and changes ends at each step.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts TourHull

variable {E W : Type}

def squareStep (E : Type) : Equiv.Perm (E × Bool × Bool) where
  toFun p := (p.1, !p.2.1, p.2.1 ^^ p.2.2)
  invFun p := (p.1, !p.2.1, (!p.2.1) ^^ p.2.2)
  left_inv := by rintro ⟨e, b, c⟩; cases b <;> cases c <;> rfl
  right_inv := by rintro ⟨e, b, c⟩; cases b <;> cases c <;> rfl

theorem squareStep_two (p : E × Bool × Bool) :
    squareStep E (squareStep E p) = (p.1, p.2.1, !p.2.2) := by
  obtain ⟨e, b, c⟩ := p
  cases b <;> cases c <;> rfl

def markVertex (ends : E → W × W) (p : E × Bool × Bool) : W :=
  if p.2.1 then (ends p.1).2 else (ends p.1).1

variable [Fintype E]

/-- The vertex orders and the square steps connect all marks. -/
private theorem mark_constant (ends : E → W × W) (hc : Connected ends univ)
    (f : E × Bool × Bool → Bool)
    (hv : ∀ i j, markVertex ends i = markVertex ends j → f i = f j)
    (hp : ∀ i, f i = f (squareStep E i)) : ∀ i j, f i = f j := by
  classical
  let g := fun v => decide (∃ i, markVertex ends i = v ∧ f i = true)
  have he (i) : g (markVertex ends i) = f i := by
    apply Bool.eq_iff_iff.mpr
    simp only [g, decide_eq_true_eq]
    exact ⟨fun ⟨j, h, hj⟩ => (hv i j h.symm).trans hj, fun hi => ⟨i, rfl, hi⟩⟩
  have hg (e : E) (_ : e ∈ (univ : Finset E)) : g (ends e).1 = g (ends e).2 :=
    (he (e, false, false)).trans ((hp _).trans (he (e, true, false)).symm)
  intro i j
  exact (he i).symm.trans ((hc g hg _ _).trans (he j))

/-- There is a cyclic order at each vertex. The resulting point has one tour mixture
for all symmetric metrics. -/
theorem graph_square_mixture [DecidableEq E] (ends : E → W × W) (hc : Connected ends univ) :
    ∃ R : Equiv.Perm (E × Bool × Bool), (∀ i, R i ≠ i) ∧
      (∀ i, markVertex ends (R i) = markVertex ends i) ∧
      (∀ f : E × Bool × Bool → Bool, (∀ i, f i = f (R i)) →
        ∀ i j, markVertex ends i = markVertex ends j → f i = f j) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (r : V) (L : ((E × Bool × Bool) × Bool) → List V),
      (∀ i, (L i).Nodup) → (∀ i j, i ≠ j → (L i).Disjoint (L j)) →
      (∀ v, ∃ i, v ∈ L i) → (∀ i, 2 ≤ (L i).length) → 3 ≤ Fintype.card V →
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ i, line c (L i)) + portSum r L (clusterCaps R (squareStep E)) c / 2) ∧
      ∃ T : V → V → V → ℝ,
        (∀ i a b, 0 ≤ T i a b) ∧ (∀ i a b, T i a b = T i b a) ∧
        (∀ i a, T i a a = 0) ∧ (∀ i a, T i i a = 0) ∧
        (∀ i, ∑ a, used T i a = 2 / 3) ∧
        residual (fun i j => 4 / 3 * x i j) T ∈ convexHull ℝ (points r) := by
  have hm (i) : ∃ j, markVertex ends i = markVertex ends j ∧ i ≠ j := by
    refine ⟨(i.1, i.2.1, !i.2.2), rfl, ?_⟩
    obtain ⟨e, b, c⟩ := i
    simp
  obtain ⟨R, hR, hv, hf⟩ := cluster_order (markVertex ends) hm
  refine ⟨R, hR, hv, hf, ?_⟩
  intro V _ _ r L hall hd hcover hL hcard
  refine cluster_mixture R (squareStep E) hR ?_ ?_ ?_ r L hall hd hcover hL hcard
  · rintro ⟨e, b, c⟩
    simp [squareStep_two]
  · intro f h i
    apply hf f h
    rw [squareStep_two]
    rfl
  · intro f h
    exact mark_constant ends hc f (hf f h)

#print axioms graph_square_mixture

end RailBridge
