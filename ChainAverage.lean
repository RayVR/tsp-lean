import ChainLeaf
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import ChainInvariant
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
An average on the stabilizer satisfies the same row sums as the initial function.
The leaf reduction then extends a zero identity from rooted sets to all sets.
-/

namespace TerminalChains
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each marked vertex is a fixed point of these symmetries. -/
def stabilizer (τ : V → V) (A : Finset V) :=
  symmetry τ ⊓ fixingSubgroup (Equiv.Perm V) (A : Set V)

omit [Fintype V] [DecidableEq V] in
theorem stabilizer_mem {τ : V → V} {A : Finset V} {σ : Equiv.Perm V} :
    σ ∈ stabilizer τ A ↔ σ ∈ symmetry τ ∧ ∀ a ∈ A, σ a = a := by
  rw [stabilizer,Subgroup.mem_inf,mem_fixingSubgroup_iff]
  rfl

/-- Sum the zero identity on rooted sets along the full orbit of a monomial. -/
theorem orbit_zero {τ : V → V} (hτ : Function.Involutive τ)
    (A : Finset V) (hA : ∀ x ∈ A, τ x ∈ A) (ht : ∀ x, τ x = x → x ∈ A)
    (D : Finset (V × V) → ℝ) (d : ℕ)
    (hinvalid : ∀ S, ¬ Valid τ S → D S = 0)
    (hroot : ∀ S, Rooted τ A S → S.card ≤ d → D S = 0)
    (hswap : ∀ S u v, D (insert (u,v) S) = D (insert (v,u) S))
    (hrow : ∀ S, S.card < d → ∀ u, ∑ v, D (insert (u,v) S) = D S) :
    ∀ S : Finset (V × V), S.card ≤ d →
      ∑ σ : stabilizer τ A, D (S.image (σ.val.prodCongr σ.val)) = 0 := by
  let F := fun (S : Finset (V × V)) =>
    ∑ σ : stabilizer τ A, D (S.image (σ.val.prodCongr σ.val))
  refine all_zero hτ A hA ht F d ?_ ?_ ?_ ?_ ?_
  · intro S hS
    refine sum_eq_zero fun σ _ => hinvalid _ ?_
    exact mt (valid_image (stabilizer_mem.mp σ.property).1 S).mp hS
  · intro S hR hs
    refine sum_eq_zero fun σ _ => hroot _ ?_ (card_image_le.trans hs)
    exact hR.image (stabilizer_mem.mp σ.property).1 (stabilizer_mem.mp σ.property).2
  · intro S u v
    refine sum_congr rfl fun σ _ => ?_
    rw [image_insert,image_insert]
    exact hswap _ _ _
  · intro S hs u
    unfold F
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp only [image_insert]
    exact (Equiv.sum_comp σ.val (fun v => D (insert (σ.val u,v)
      (S.image (σ.val.prodCongr σ.val))))).trans (hrow _ (card_image_le.trans_lt hs) _)
  · intro σ hσ hfix S
    let σ' : stabilizer τ A := ⟨σ,stabilizer_mem.mpr ⟨hσ,hfix⟩⟩
    unfold F
    refine (sum_congr rfl ?_).trans
      (Equiv.sum_comp (Equiv.mulRight σ')
        (fun ρ : stabilizer τ A => D (S.image (ρ.val.prodCongr ρ.val))))
    intro ρ _
    rw [image_image]
    rfl

#print axioms orbit_zero

end TerminalChains
