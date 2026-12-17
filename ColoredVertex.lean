import SubtourVertex
import VertexDirection
import TightSpan
import SupportRank
import SlackColors

namespace FractionalCuts

theorem colored_vertex_ordered {V : Type} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (c : V → V → ℝ) :
    ∃ y, SubtourFeasible y ∧ objective c y ≤ objective c x ∧
      ∃ f : V → Fin 4, ∀ a b, 0 < y a b → f a ≠ f b := by
  obtain ⟨y, hy, hcost, hmid⟩ := exists_subtour_vertex c hx
  obtain ⟨L, hLtight, hLlaminar, hspan⟩ := exists_laminar_tight_span hy
  have hkernel : ∀ z : V → V → ℝ,
      (∀ u v, z u v = z v u) →
      (∀ u v, y u v = 0 → z u v = 0) →
      (∀ S ∈ L, cutWeight z S = 0) → z = 0 := by
    intro z hsymm hsupp hcuts
    apply direction_zero hy hmid z hsymm hsupp
    exact hspan z hsymm hsupp hcuts
  have hedge : ∀ U : Finset V, U.Nonempty →
      (innerEdges y U).card < 2 * U.card :=
    innerEdges_card_lt_twice hy L hLlaminar hkernel
  obtain ⟨f, hf⟩ := exists_four_coloring hy hedge
  exact ⟨y, hy, hcost, f, hf⟩

theorem colored_vertex {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (c : V → V → ℝ) :
    ∃ y, SubtourFeasible y ∧ objective c y ≤ objective c x ∧
      ∃ f : V → Fin 4, ∀ a b, 0 < y a b → f a ≠ f b := by
  let oldDec : DecidableEq V := inferInstance
  let e := Fintype.equivFin V
  let order : LinearOrder V := LinearOrder.lift' e e.injective
  letI : LinearOrder V := order
  have hdec : oldDec = order.toDecidableEq := Subsingleton.elim _ _
  have hx' : @SubtourFeasible V _ order.toDecidableEq x := by
    rw [← hdec]
    exact hx
  obtain ⟨y, hy, hcost, f, hf⟩ := colored_vertex_ordered hx' c
  refine ⟨y, ?_, hcost, f, hf⟩
  show @SubtourFeasible V _ oldDec y
  rw [hdec]
  exact hy

#print axioms colored_vertex_ordered
#print axioms colored_vertex

end FractionalCuts
