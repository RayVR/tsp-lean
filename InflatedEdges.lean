import ComplementaryPrice
import ComplementaryTour

/-!
# Complementary colors on doubled paths

The first color uses one copy of each segment if the path is not in `D`.
The second color uses the two copies on each path in `D`.
A repair for the first color needs only one copy of each such segment.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
    (r : V) (L : I → List V) (R : Equiv.Perm (I × Bool))

/-- Keep the two copies of each segment and one copy of each edge between ports. -/
def inflated : (I × Bool) ⊕ (RailEdge L × Bool) → V × V :=
  Sum.elim (fun j => (portCity r L j, portCity r L (R j))) (fun e => railEnds L e.1)

def pathColor (D : Finset I) (S : Finset (I × Bool)) :
    Finset ((I × Bool) ⊕ (RailEdge L × Bool)) :=
  by classical exact univ.filter (Sum.elim (fun j => j ∈ S) (fun e => e.1.1 ∉ D ∧ e.2 = false))

def pathRepair (D : Finset I) (H : Finset (I × Bool)) (c : RailEdge L → Bool) :
    Finset ((I × Bool) ⊕ (RailEdge L × Bool)) :=
  by classical exact univ.filter (Sum.elim (fun j => j ∈ H) (fun e => e.1.1 ∈ D ∧ e.2 = c e.1))

end
end RailBridge
