import CubicLinks.Two
import CubicLinks.Separate

/-!
# Twelve tours on a network of cubic blocks

The tours use the same six pairs of colors for every metric.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

open TSPRealTours FractionalCuts

omit [Fintype I] in
theorem Blocks.tours [Nontrivial V] (h : Blocks g k l) (ho : Outside g l D)
    (hz : ∀ r : Fin 3, (edges k r.succ ∩ Z).card + D.card ≤ 2)
    (hc : SixAcross g k Z) (r : V) :
    ∃ a : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (a i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (a i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z, c (g e).1 (g e).2) / 6 := by
  have hg := h.quartic hc
  exact twelve_saved (p := cut k) (connected_of_four_cuts hg.cuts)
    (fun j b => even_color (h.proper.parity j) hg b) r Z (h.budget ho hz hc)

#print axioms Blocks.tours

end
end RailBridge.CubicLinks
