import TriangleCoin

/-!
# Boundary choices at a distinguished label

The first law uses independent bits.
The other laws use dependent bits at the root.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

variable (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (k : Fin 3)

def shift (o : I → Bool) (i : I) : Bool :=
  let m := mark R D (r,true)
  if k ≠ 0 ∧ r ∉ D ∧ i = m.1 then
    Bool.xor m.2 (Bool.not (Bool.xor (oddBit R D o (r,false))
      (Bool.xor (decide (k = 2)) (decide ((R (R (r,true))).1 ∈ D)))))
  else o i

def rootBit (o : I → Bool) (p : I × Bool) : Bool :=
  oddBit R D (shift R D r k o) p ^^ decide (k ≠ 0 ∧ mark R D p = (r,true))

def rootPorts (o : I → Bool) (i : I) : Fin 4 → Bool :=
  ![rootBit R D r k o (i,false),rootBit R D r k o (R (R (i,false))),
    rootBit R D r k o (i,true),rootBit R D r k o (R (R (i,true)))]

/-- Two unmarked labels do not use the same pair of marks. -/
def separate (i : I) : Prop :=
  ∃ b : Bool, ∀ c : Bool, (mark R D (i,b)).1 ≠ (mark R D (r,c)).1

end
end CutParityLaw.Triangles
