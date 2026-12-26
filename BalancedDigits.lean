import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# A projection by signed digits

Project a vector of D integers to one residue in base 2L+1.
The vectors in the cube from −L to L represent the residues
exactly once. The largest absolute digit gives the minimum
number of simultaneous unit steps.
-/

namespace RailBridge.Digits
open Finset
noncomputable section

variable {D L : ℕ}

/-- The digit of index zero has weight one. -/
def project (L : ℕ) (v : Fin D → ℤ) : ZMod ((2*L+1)^D) :=
  ∑ i, (v i : ZMod ((2*L+1)^D)) * ↑((2*L+1)^i.val : ℕ)

theorem project_add (L : ℕ) (v w : Fin D → ℤ) :
    project L (v + w) = project L v + project L w := by
  simp only [project,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem project_sub (L : ℕ) (v w : Fin D → ℤ) :
    project L (v - w) = project L v - project L w := by
  simp only [project,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

theorem project_neg (L : ℕ) (v : Fin D → ℤ) : project L (-v) = -project L v := by
  simp [project,sum_neg_distrib]

private theorem project_digits (f : Fin D → Fin (2*L+1)) :
    project L (fun i => ((f i).val : ℤ)) = ↑(finFunctionFinEquiv f).val := by
  rw [finFunctionFinEquiv_apply]
  simp [project]

/-- The projection is injective on the full cube of signed digits. -/
theorem cube_injective {v w : Fin D → ℤ}
    (hv : ∀ i, (v i).natAbs ≤ L) (hw : ∀ i, (w i).natAbs ≤ L)
    (he : project L v = project L w) : v = w := by
  let f (i : Fin D) : Fin (2*L+1) := ⟨(v i + L).toNat,by have := hv i; omega⟩
  let g (i : Fin D) : Fin (2*L+1) := ⟨(w i + L).toNat,by have := hw i; omega⟩
  let a (_ : Fin D) := (L : ℤ)
  have hf : (fun i => ((f i).val : ℤ)) = v + a := by
    funext i
    simp only [f,Pi.add_apply,a]
    have := hv i
    omega
  have hg : (fun i => ((g i).val : ℤ)) = w + a := by
    funext i
    simp only [g,Pi.add_apply,a]
    have := hw i
    omega
  have hh : (↑(finFunctionFinEquiv f).val : ZMod ((2*L+1)^D)) =
      ↑(finFunctionFinEquiv g).val := by
    rw [← project_digits,← project_digits,hf,hg,project_add,project_add,he]
  have hval := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (finFunctionFinEquiv f).isLt,
    ZMod.val_natCast_of_lt (finFunctionFinEquiv g).isLt] at hval
  have hfg : f = g := finFunctionFinEquiv.injective (Fin.ext hval)
  rw [hfg,hg] at hf
  exact (add_right_cancel hf).symm

theorem signed_digits (L D : ℕ) (x : ZMod ((2*L+1)^D)) :
    ∃ v : Fin D → ℤ, project L v = x ∧ ∀ i, (v i).natAbs ≤ L := by
  haveI : NeZero ((2*L+1)^D) := ⟨pow_ne_zero _ (by omega)⟩
  let a (_ : Fin D) := (L : ℤ)
  let z := x + project L a
  let f := finFunctionFinEquiv.symm (⟨z.val,ZMod.val_lt z⟩ : Fin ((2*L+1)^D))
  refine ⟨(fun i => ((f i).val : ℤ)) - a,?_,?_⟩
  · rw [project_sub,project_digits]
    unfold f
    rw [Equiv.apply_symm_apply]
    simp [z]
  intro i
  simp only [Pi.sub_apply,a]
  have := (f i).isLt
  omega

#print axioms cube_injective
#print axioms signed_digits

end
end RailBridge.Digits
