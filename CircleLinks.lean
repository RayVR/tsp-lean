import SquareOddLift

/-!
# Complete switches and single links

Each square in `S` exchanges its two heavy sides for its two light sides.
The set `D` gives the other heavy sides to delete.
Each edge of `T` adds one light link.
-/

namespace FundamentalMatch

open Finset

variable {I W : Type} [Fintype I] [DecidableEq I]

/-- Heavy sides left after all switches and deletions. -/
def heavySlots (S : Finset I) (D : Finset (I × Bool)) : Finset (I × Bool) :=
  univ.filter fun x => x.1 ∉ S ∧ x ∉ D

/-- The edge list preserves the multiplicity of different choices. -/
def linkedEdges {E : Type} (v : (I × Bool × Bool) ≃ W) (m : E → W × W)
    (S T : Finset I) (D : Finset (I × Bool)) (b : ↥T → W × W) :
    E ⊕ ↥(heavySlots S D) ⊕ (↥S × Bool) ⊕ ↥T → W × W :=
  Sum.elim m (Sum.elim (fun x => (v (x.val.1,x.val.2,false), v (x.val.1,x.val.2,true)))
    (Sum.elim (fun x => (v (x.1.val,false,x.2), v (x.1.val,true,x.2))) b))

end FundamentalMatch
