import TripleTour
import GraphicTour
import StandardSOS

/-!
# Graphic triple-city metrics

The unit edges give a simple graph for the triple-city cost.
-/

namespace TripleMetric

open Finset Localizing StandardSA StandardSOS TSPRealTours

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem unit_irrefl (A : V → V → Prop) (x : City V) : ¬ unit A x x := by
  rcases x with ⟨u, i⟩
  fin_cases i <;> simp [unit, internal, directed]

/-- The unit edges of the triple-city construction. -/
def graph (A : V → V → Prop) : SimpleGraph (City V) where
  Adj := unit A
  symm _ _ h := unit_symm.mp h
  loopless := unit_irrefl A

omit [Fintype V] [DecidableEq V] in
@[simp] theorem graph_adj {A : V → V → Prop} {x y : City V} :
    (graph A).Adj x y ↔ unit A x y := Iff.rfl

omit [DecidableEq V] in
/-- Zero nonedge moments imply connectivity of the unit graph. -/
theorem connected_of_sos [LinearOrder (City V)] (A : V → V → Prop)
    (hcard : 3 ≤ Fintype.card V) {r : ℕ} (_hr : 1 ≤ r)
    {y : Finset (Edge (City V)) → ℝ} (hy : StandardSOS.Feasible r y)
    (hzero : ∀ e : Edge (City V), ¬ unit A e.1.1 e.1.2 → y {e} = 0) :
    (graph A).Connected := by
  classical
  letI : DecidableEq (City V) := LinearOrder.toDecidableEq
  letI : DecidableEq (Edge (City V)) := inferInstance
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply SimpleGraph.Connected.mk
  intro u v
  by_contra huv
  let f : City V → Bool := fun x ↦ decide ((graph A).Reachable u x)
  have hf : ∃ a b, f a ≠ f b := by
    refine ⟨u, v, ?_⟩
    simp [f, SimpleGraph.Reachable.refl, huv]
  have hnonneg := psd_nonneg (hy.subtour_psd f hf) (S := ∅) (by simp)
  have hsum : ∑ e ∈ StandardSOS.cutEdges f, y {e} = 0 := by
    apply sum_eq_zero
    intro e he
    apply hzero e
    intro hadj
    have hadjG : (graph A).Adj e.1.1 e.1.2 := hadj
    have hiff : (graph A).Reachable u e.1.1 ↔ (graph A).Reachable u e.1.2 :=
      ⟨fun h ↦ h.trans hadjG.reachable,
        fun h ↦ h.trans hadjG.symm.reachable⟩
    have hsame : f e.1.1 = f e.1.2 := by simp [f, hiff]
    have hcut : f e.1.1 ≠ f e.1.2 := by
      simpa [StandardSOS.cutEdges] using he
    exact hcut hsame
  have : 0 ≤ (-2 : ℝ) := by
    simpa [subtourResidual, linearResidual, hy.normalized, hsum] using hnonneg
  norm_num at this

omit [Fintype V] in
/-- The graph distance dominates the triple-city cost. -/
theorem cost_le_distance {A : V → V → Prop} (hconn : (graph A).Connected)
    (x y : City V) : cost A x y ≤ GraphicTour.distance (graph A) x y := by
  by_cases hxy : x = y
  · subst y
    simp [cost_diag, GraphicTour.distance, SimpleGraph.dist_self]
  by_cases hu : unit A x y
  · have hd : (graph A).dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu
    simp [GraphicTour.distance, cost, hxy, hu, hd]
  · have hzero : (graph A).dist x y ≠ 0 :=
      (hconn.dist_eq_zero_iff).not.mpr hxy
    have hone : (graph A).dist x y ≠ 1 :=
      (SimpleGraph.dist_eq_one_iff_adj.not.mpr hu)
    have htwo : 2 ≤ (graph A).dist x y := by omega
    simp only [cost, hxy, hu, if_false, GraphicTour.distance]
    exact_mod_cast htwo

omit [Fintype V] [DecidableEq V] in
/-- Graph distance is one on each unit pair. -/
theorem distance_eq_one {A : V → V → Prop} {x y : City V} (h : unit A x y) :
    GraphicTour.distance (graph A) x y = 1 := by
  change ((graph A).dist x y : ℝ) = 1
  norm_cast
  exact SimpleGraph.dist_eq_one_iff_adj.mpr h

omit [Fintype V] in
/-- The graph distance dominates the triple-city cost on each closed tour. -/
theorem pathCost_le_distance {A : V → V → Prop} (hconn : (graph A).Connected)
    (a z : City V) (l : List (City V)) :
    pathCost (cost A) a l z ≤ pathCost (GraphicTour.distance (graph A)) a l z := by
  induction l generalizing a with
  | nil => exact cost_le_distance hconn a z
  | cons b l ih =>
      simp only [pathCost]
      exact add_le_add (cost_le_distance hconn a b) (ih b)

#print axioms connected_of_sos
#print axioms cost_le_distance
#print axioms pathCost_le_distance

end

end TripleMetric
