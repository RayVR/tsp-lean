import Mathlib.GroupTheory.Perm.Sign

/-!
# Double-swap conjugation and commutation

This file proves two properties of the product of two disjoint swaps.
The first theorem uses a 3-cycle to form two conjugates of the product.
The product of these two conjugates is equal to the initial permutation.
The second theorem proves that a permutation commutes with the product if all four elements are fixed points.
-/

namespace EvenMoves
open Equiv

theorem conjugates {V : Type} [Fintype V] [DecidableEq V] (a b c d : V) (hn : [a,b,c,d].Nodup) :
    let g := Equiv.swap a b * Equiv.swap c d
    Equiv.Perm.sign g = 1 ∧ g * g = 1 ∧
    ∃ h : Equiv.Perm V, Equiv.Perm.sign h = 1 ∧
      (∀ x, x ∉ [a,b,c,d] → h x = x) ∧
      (h * g * h⁻¹) * (h⁻¹ * g * h) = g := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  rcases hn with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  intro g
  refine ⟨?_, ?_, Equiv.swap a b * Equiv.swap b c, ?_, ?_, ?_⟩
  · simp [g, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hcd]
  · have hcomm : Commute (Equiv.swap a b) (Equiv.swap c d) := by
      apply Perm.Disjoint.commute
      intro x
      by_cases hxc : x = c
      · left; subst hxc; exact swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)
      · by_cases hxd : x = d
        · left; subst hxd; exact swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd)
        · right; exact swap_apply_of_ne_of_ne hxc hxd
    calc g * g = (Equiv.swap a b * Equiv.swap a b) * (Equiv.swap c d * Equiv.swap c d) :=
          (hcomm.mul_mul_mul_comm (Equiv.swap a b) (Equiv.swap c d)).symm
      _ = 1 := by simp [swap_mul_self]
  · simp [Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hbc]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rcases hx with ⟨hxa, hxb, hxc, _⟩
    simp [Perm.mul_apply, swap_apply_def, hxa, hxb, hxc]
  · ext x
    simp only [g, mul_inv_rev, swap_inv, Perm.mul_apply]
    by_cases hxa : x = a
    · subst hxa
      simp [swap_apply_def, hab, hac, had, hbc, hbd, hcd,
        Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
    · by_cases hxb : x = b
      · subst hxb
        simp [swap_apply_def, hab, hac, had, hbc, hbd, hcd,
          Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
      · by_cases hxc : x = c
        · subst hxc
          simp [swap_apply_def, hab, hac, had, hbc, hbd, hcd,
            Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
        · by_cases hxd : x = d
          · subst hxd
            simp [swap_apply_def, hab, hac, had, hbc, hbd, hcd,
              Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
          · simp [swap_apply_def, hxa, hxb, hxc, hxd]

theorem swap_commute {V : Type} [DecidableEq V] (a b c d : V) (g : Equiv.Perm V)
    (ha : g a = a) (hb : g b = b) (hc : g c = c) (hd : g d = d) :
    Commute g (Equiv.swap a b * Equiv.swap c d) := by
  have hdisj : ∀ u v : V, g u = u → g v = v → Perm.Disjoint g (Equiv.swap u v) := by
    intro u v hu hv x
    by_cases hxu : x = u
    · left; subst hxu; exact hu
    · by_cases hxv : x = v
      · left; subst hxv; exact hv
      · right; exact swap_apply_of_ne_of_ne hxu hxv
  exact ((hdisj a b ha hb).mul_right (hdisj c d hc hd)).commute

#print axioms conjugates
#print axioms swap_commute

end EvenMoves
