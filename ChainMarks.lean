import ChainComponents
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
The marked vertices contain all terminals and the mates of all marked vertices.
The partial matching determines the initial steps from each mark.
-/

namespace TerminalChains
open Finset

variable {V : Type} [DecidableEq V]

/-- Each component with a selected edge contains a mark. -/
def Rooted (τ : V → V) (A : Finset V) (S : Finset (V × V)) : Prop :=
  ∀ e ∈ S, ∃ a ∈ A, Linked τ S a e.1

/-- Follow one selected edge, then the fixed involution. -/
def Guard (τ : V → V) (P : Finset (V × V)) (x : V) : ℕ → Prop
  | 0 => True
  | d+1 => ∃ y, ((x,y) ∈ P ∨ (y,x) ∈ P) ∧ Guard τ P (τ y) d

/-- Vertex permutations that map fixed links to fixed links. -/
def symmetry (τ : V → V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ x, σ (τ x) = τ (σ x)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (congrArg a (hb x)).trans (ha (b x))
  inv_mem' := by
    intro a ha x
    apply a.injective
    change a (a.symm (τ x)) = a (τ (a.symm x))
    simp [ha _]


/-- A permutation can interchange two unmarked vertices and their mates. -/
theorem exists_outside_perm {τ : V → V} {B : Finset V} {u v : V}
    (hτ : Function.Involutive τ) (hc : ∀ x ∈ B, τ x ∈ B)
    (ht : ∀ x, τ x = x → x ∈ B) (hu : u ∉ B) (hv : v ∉ B) :
    ∃ σ : Equiv.Perm V, σ ∈ symmetry τ ∧ (∀ x ∈ B, σ x = x) ∧ σ u = v := by
  have hu' : τ u ∉ B := fun h => hu (by simpa only [hτ u] using hc _ h)
  have hv' : τ v ∉ B := fun h => hv (by simpa only [hτ v] using hc _ h)
  have hnu : τ u ≠ u := fun h => hu (ht u h)
  have hnv : τ v ≠ v := fun h => hv (ht v h)
  by_cases h : τ u = v
  · subst v
    refine ⟨Equiv.swap u (τ u),?_,?_,Equiv.swap_apply_left _ _⟩
    · intro x
      by_cases h1 : x = u
      · subst x
        simp [hτ u]
      by_cases h2 : x = τ u
      · subst x
        simp [hτ u]
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => h2 (hτ.eq_iff.mp e))
        (hτ.injective.ne h1),Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact fun _ hx => Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hu)
        (ne_of_mem_of_not_mem hx hu')
  have h' : τ v ≠ u := fun e => h (by rw [← e,hτ v])
  let σ := (Equiv.swap u v).trans (Equiv.swap (τ u) (τ v))
  have h1 : σ u = v := by
    simp only [σ,Equiv.trans_apply,Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hnv.symm
  have h2 : σ v = u := by
    simp only [σ,Equiv.trans_apply,Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne hnu.symm h'.symm
  have h3 : σ (τ u) = τ v := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hnu h,Equiv.swap_apply_left]
  have h4 : σ (τ v) = τ u := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h' hnv,Equiv.swap_apply_right]
  have fix (x : V) (a : x ≠ u) (b : x ≠ v) (c : x ≠ τ u) (d : x ≠ τ v) : σ x = x := by
    simp only [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b,
      Equiv.swap_apply_of_ne_of_ne c d]
  refine ⟨σ,?_,?_,h1⟩
  · intro x
    by_cases a : x = u
    · rw [a,h1,h3]
    by_cases b : x = v
    · rw [b,h2,h4]
    by_cases c : x = τ u
    · rw [c,hτ u,h1,h3,hτ v]
    by_cases d : x = τ v
    · rw [d,hτ v,h2,h4,hτ u]
    rw [fix x a b c d,fix (τ x) (fun e => c (hτ.eq_iff.mp e))
      (fun e => d (hτ.eq_iff.mp e)) (hτ.injective.ne a) (hτ.injective.ne b)]
  · exact fun x hx => fix x (ne_of_mem_of_not_mem hx hu) (ne_of_mem_of_not_mem hx hv)
      (ne_of_mem_of_not_mem hx hu') (ne_of_mem_of_not_mem hx hv')

#print axioms exists_outside_perm

end TerminalChains
