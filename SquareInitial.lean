import MatchingLabels
import SquarePaths
import SquareThirds

/-!
# A distribution for each choice of square rows

Each edge label occurs on one sixth of the list.
The two labels of a unit edge then give one third.
-/

namespace SquareAxes

open Finset FractionalCuts
open scoped Classical

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Point v x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) [DecidableEq I]

include h hn in
theorem Point.initial_law :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (D : J → V → Bool) (M : J → I → Bool), Law v x a D M := by
  obtain ⟨J,_,_,F,ht,hf⟩ := (aux_thirds_point h hn a).label_cover (auxEnds h hn a)
    (by decide) (auxEnds_loopless h hn a) (auxEnds_regular h hn a)
  refine ⟨J,inferInstance,inferInstance,fun j => labelD (F j),fun j => labelM (F j),
    fun j => ⟨label_unit h hn a F ht j,?_⟩,label_freq h hn a F ht hf⟩
  exact label_count h hn a F ht j

#print axioms Point.initial_law

end
end SquareAxes
