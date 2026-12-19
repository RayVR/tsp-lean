import RationalSplitCover
import OpenShore

/-!
# A binary choice for each member of a perfect matching

In a triangle, use the path through its marked vertex or the opposite edge.
The two triangles at a marked vertex choose different alternatives.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

variable (R : Equiv.Perm (I × Bool)) (D : Finset I)

/-- The incidence of the matching edge at a triangle. -/
def mark (p : I × Bool) : I × Bool :=
  if p.1 ∈ D then p else if (R p).1 ∈ D then R p else R (R p)

def active (o : I → Bool) (p : I × Bool) : Bool :=
  o (mark R D p).1 == (mark R D p).2

def oddBit (o : I → Bool) (p : I × Bool) : Bool :=
  active R D o p ^^ decide ((R (R p)).1 ∈ D)

def available (o : I → Bool) (p : I × Bool) : Bool :=
  !active R D o p && !decide ((R (R p)).1 ∈ D)

def edge (p : I × Bool) : I × I := (p.1,(R p).1)

def ports (o : I → Bool) (i : I) : Fin 4 → Bool :=
  ![oddBit R D o (i,false),oddBit R D o (R (R (i,false))),
    oddBit R D o (i,true),oddBit R D o (R (R (i,true)))]

def law {k : ℕ} (_x : Fin (3*k) × (I → Bool)) : ℝ :=
  1 / (Fintype.card (Fin (3*k) × (I → Bool)) : ℝ)

end
end CutParityLaw.Triangles
