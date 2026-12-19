import RootChoice
import TriangleMean

/-!
# Edge probabilities for each root law

A change of all bits interchanges the two choices of each triangle.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {D : Finset I} {r : I} {s : Fin 3}

omit [Fintype I] in
theorem shift_compl (o : I → Bool) (i : I) :
    shift R D r s (fun j => !o j) i = !shift R D r s o i := by
  simp only [shift,odd_compl]
  split
  · generalize (mark R D (r,true)).2 = a
    generalize oddBit R D o (r,false) = b
    generalize Bool.xor (decide (s = 2)) (decide ((R (R (r,true))).1 ∈ D)) = c
    cases a <;> cases b <;> cases c <;> rfl
  rfl

omit [Fintype I] in
theorem root_compl (o : I → Bool) (p : I × Bool) :
    rootBit R D r s (fun i => !o i) p = !rootBit R D r s o p := by
  have h : shift R D r s (fun i => !o i) = fun i => !shift R D r s o i :=
    funext (shift_compl o)
  simp only [rootBit,h,odd_compl]
  cases oddBit R D (shift R D r s o) p <;>
    cases decide (s ≠ 0 ∧ mark R D p = (r,true)) <;> rfl

#print axioms root_compl

end
end CutParityLaw.Triangles
