import CapFlowCover
import CycleExpansion
import RailNecessaryCut
import ListPortBudget

/-!
# Three exact walks on two short cycles and triangles

Paths of zero steps are allowed in the construction.
If every path has at least two steps, the flow test is necessary.
-/

namespace RailBridge.CapWord
open Finset Subdivision RailMixture FractionalCuts TSPRealTours

variable {E I J V : Type} [Fintype E] [DecidableEq E] [Nontrivial E]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (E × Bool)} {U : Word I (E × Bool)} {W : Word J (E × Bool)}

/-- The three connected even spanning walks have aggregate counts exactly 4x. -/
def ThreeWalks (x : V → V → ℝ) : Prop :=
  ∃ F : Fin 3 → V → V → ℕ,
    (∀ j u v, F j u v = F j v u) ∧
    (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
    ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * x u v

omit [DecidableEq V] in
theorem ThreeWalks.budget {x : V → V → ℝ} (h : ThreeWalks x) : WalkBudget x 1 := by
  obtain ⟨F,hs,hc,hb⟩ := h
  refine ⟨F,hs,hc,?_⟩
  intro u v
  simpa using (hb u v).le

variable (r : V) (L : E → List V)
    (hd : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hl : ∀ v, ∃ e, v ∈ L e)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ e, line c (L e)) + portSum r L R c / 2)

include hd hl hx hv

/-- Three walks suffice for every choice of path lengths, including zero.
The same flow works for every such choice. -/
theorem Pair.three_walks (h : Pair R U W)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hn : ∀ e, 1 ≤ (L e).length) (hf : KleinFlow R) : ThreeWalks x := by
  have h4 := CyclePorts.four_of_feasible R r L hd hl hn hx hv
  have hR := CyclePorts.loopless_of_four R h4
  have hw := walk_budget_of_split hl hn hR hx hv ((h.three_iff hs ht hR h4).mpr hf)
  have he := CyclePorts.exact_of_budget r L R hx hv (by decide : 0 < 1) hw
  simpa [ThreeWalks] using he

/-- With long paths three walks require a flow, for any number of
cycles of any lengths. A budget inequality suffices for this direction. -/
theorem flow_of_budget (hn : ∀ e, 3 ≤ (L e).length)
    (hu : ∀ e, (L e).Nodup) (hw : WalkBudget x 1) : KleinFlow R := by
  have h4 := CyclePorts.four_of_feasible R r L hd hl
    (fun i => by have := hn i; omega) hx hv
  have hR := CyclePorts.loopless_of_four R h4
  have hp := (walk_budget_iff_list_ports r L hu hd hl (fun i => by have := hn i; omega)
    hR hx hv).mp hw
  exact Klein.necessary hR (hp.split_of_long hR (fun i => by have := hn i; omega))

/-- The exact three-walk criterion for two short cycles with triangles. -/
theorem Pair.three_walks_iff (h : Pair R U W)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hn : ∀ e, 3 ≤ (L e).length) (hu : ∀ e, (L e).Nodup) :
    ThreeWalks x ↔ KleinFlow R :=
  ⟨fun hw => flow_of_budget r L hd hl hx hv hn hu hw.budget,
    h.three_walks r L hd hl hx hv hs ht (fun i => by have := hn i; omega)⟩

#print axioms Pair.three_walks
#print axioms Pair.three_walks_iff

end RailBridge.CapWord
