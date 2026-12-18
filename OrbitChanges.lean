import CapAlternation

/-!
# Color changes on a permutation cycle

The sum modulo two counts each vertex color two times.
-/

namespace RailBridge

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem even_changes (b : Equiv.Perm I) (θ : I → Bool) (i : I) :
    Even (((orbit b i).filter fun j => θ (b j) ≠ θ j).card) := by
  let w (j : I) : ZMod 2 := if θ j then 1 else 0
  have hx (j) : (if θ (b j) ≠ θ j then (1 : ZMod 2) else 0) = w (b j) + w j := by
    simp only [w]
    cases θ (b j) <;> cases θ j <;> decide
  have hsum : (∑ j ∈ orbit b i, w (b j)) = ∑ j ∈ orbit b i, w j := by
    apply sum_bij' (fun j _ => b j) (fun j _ => b.symm j)
    · intro j hj
      simpa [orbit] using hj
    · intro j hj
      have h : b.SameCycle i (b (b.symm j)) := by simpa [orbit] using hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [Equiv.Perm.sameCycle_apply_right] using h
    · intros
      simp
    · intros
      simp
    · intros
      rfl
  have hz : (∑ _ ∈ (orbit b i).filter (fun j => θ (b j) ≠ θ j), (1 : ZMod 2)) = 0 := by
    simp only [sum_filter, hx, sum_add_distrib, hsum]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  simpa [ZMod.eq_zero_iff_even] using hz

#print axioms even_changes

end RailBridge
