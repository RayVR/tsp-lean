import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# A circuit with a double edge for each link between groups

A position is a visit to a vertex. Its edge goes to the next position.
The two edges of each pair join the same two groups in either order.
Each group is connected by its internal edges.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}

/-- A pair for each link between groups. The groups can have internal edges. -/
structure Doubled (R : Equiv.Perm (I × Bool)) (u v : J → I × Bool) (site : I → B) : Prop where
  first : Function.Injective u
  second : Function.Injective v
  apart : ∀ j k, u j ≠ v k
  outside : ∀ p, site p.1 ≠ site (R p).1 ↔ (∃ j, u j = p) ∨ ∃ j, v j = p
  parallel : ∀ j, (site (u j).1 = site (v j).1 ∧ site (R (u j)).1 = site (R (v j)).1) ∨
    (site (u j).1 = site (R (v j)).1 ∧ site (R (u j)).1 = site (v j).1)
  inside : ∀ f : I → 𝔽, (∀ p, site p.1 = site (R p).1 → f p.1 = f (R p).1) →
    ∃ g : B → 𝔽, ∀ i, f i = g (site i)

/-- The two bits on an edge pair have the prescribed sum. -/
def Sums (u v : J → I × Bool) (x : I × Bool → 𝔽) (s : J → 𝔽) : Prop :=
  ∀ j, x (u j) + x (v j) = s j

/-- Flow conservation on the graph of groups. -/
def Conserved (R : Equiv.Perm (I × Bool)) (u : J → I × Bool) (site : I → B)
    (s : J → 𝔽) : Prop :=
  ∀ g : B → 𝔽, ∑ j, s j * (g (site (u j).1) + g (site (R (u j)).1)) = 0

def change (R : Equiv.Perm (I × Bool)) (x : I × Bool → 𝔽) (p : I × Bool) : 𝔽 :=
  x p + x (R.symm p)

def balanced (R : Equiv.Perm (I × Bool)) (x : I × Bool → 𝔽) : Prop :=
  ∀ i, change R x (i,false) = change R x (i,true)

def boundary (R : Equiv.Perm (I × Bool)) : ((I × Bool → 𝔽) →ₗ[𝔽] (I → 𝔽)) where
  toFun x i := change R x (i,false) + change R x (i,true)
  map_add' x y := by
    funext i
    simp only [change,Pi.add_apply]
    ac_rfl
  map_smul' c x := by
    funext i
    simp only [change,Pi.smul_apply,smul_add,RingHom.id_apply]

theorem bit_cancel (x : 𝔽) : x + x = 0 := by revert x; decide
theorem bit_eq (x y : 𝔽) : x + y = 0 ↔ x = y := by revert x y; decide

omit [Fintype I] [DecidableEq I] in
theorem balanced_iff {x : I × Bool → 𝔽} : balanced R x ↔ boundary R x = 0 := by
  simp only [balanced,funext_iff,boundary,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,bit_eq]

omit [Fintype I] [DecidableEq I] in
theorem change_add (x y : I × Bool → 𝔽) (p) :
    change R (x+y) p = change R x p + change R y p := add_add_add_comm _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem change_smul (c : 𝔽) (x : I × Bool → 𝔽) (p) :
    change R (c • x) p = c * change R x p := (mul_add _ _ _).symm

omit [Fintype I] in
theorem boundary_one (R : Equiv.Perm (I × Bool)) (p) :
    boundary R (Pi.single p 1) = Pi.single p.1 1 + Pi.single (R p).1 1 := by
  have pick (i : I) (a : I × Bool) :
      (Pi.single a 1 : I × Bool → 𝔽) (i,false) + (Pi.single a 1 : I × Bool → 𝔽) (i,true) =
        (Pi.single a.1 1 : I → 𝔽) i := by
    rcases a with ⟨j,_|_⟩ <;> simp [Pi.single_apply]
  have flip (q) : (Pi.single p 1 : I × Bool → 𝔽) (R.symm q) = (Pi.single (R p) 1 : I × Bool → 𝔽) q := by
    simp [Pi.single_apply,Equiv.symm_apply_eq]
  funext i
  change change R (Pi.single p 1) (i,false) + change R (Pi.single p 1) (i,true) = _
  rw [Pi.add_apply]
  unfold change
  rw [flip,flip,add_add_add_comm,pick,pick]

omit [DecidableEq I] in
theorem boundary_eval (R : Equiv.Perm (I × Bool)) (x : I × Bool → 𝔽) (f : I → 𝔽) :
    (∑ i, boundary R x i * f i) = ∑ p, x p * (f p.1 + f (R p).1) := by
  change (∑ i, (change R x (i,false) + change R x (i,true)) * f i) = _
  have he : (∑ p, change R x p * f p.1) = ∑ p, x p * (f p.1 + f (R p).1) := by
    simp only [change,add_mul,mul_add,sum_add_distrib]
    rw [← Equiv.sum_comp R (fun p => x (R.symm p) * f p.1)]
    simp
  rw [← he,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,add_mul,add_comm]

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem Doubled.same (h : Doubled R u v site) (j : J) (g : B → 𝔽) :
    g (site (u j).1) + g (site (R (u j)).1) =
      g (site (v j).1) + g (site (R (v j)).1) := by
  rcases h.parallel j with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact add_comm _ _

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem Doubled.paid (h : Doubled R u v site) (j : J) :
    site (u j).1 ≠ site (R (u j)).1 ∧ site (v j).1 ≠ site (R (v j)).1 :=
  ⟨(h.outside _).mpr (.inl ⟨j,rfl⟩),(h.outside _).mpr (.inr ⟨j,rfl⟩)⟩

#print axioms boundary_one
#print axioms boundary_eval

end
end RailBridge.Pairs
