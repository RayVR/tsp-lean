import AffineTours
import BinaryAvoidance

/-!
# A tour length on several permutation cycles

A permutation suffices when the total demand is zero on each cycle.
Each of its steps then needs just one input.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V I J : Type} [Fintype V] {d : V → I → 𝔽} {P : Equiv.Perm V}

/-- Test the sum on all unions of permutation cycles. -/
def BalancedOn (P : Equiv.Perm V) (d : V → I → 𝔽) : Prop :=
  ∀ i, ∀ f : V → 𝔽, (∀ v, f (P v) = f v) → (∑ v, d v i * f v) = 0

theorem BalancedOn.inputs (h : BalancedOn P d) :
    ∃ a : V → I → 𝔽, ∀ v, a v + a (P.symm v) = d v := by
  classical
  let g (v : V) := (v,P v)
  have he (i : I) := Uniform.marked_boundary (g := g) ∅ (fun v => d v i) (by
    intro f hf
    exact h i f fun v => (sub_eq_zero.mp (hf v (by simp))).symm)
  choose a _ ha using he
  refine ⟨fun v i => a i v,fun v => ?_⟩
  funext i
  have hp := ha i (fun w => if w = v then 1 else 0)
  have hh (v w : V) : P v = w ↔ v = P.symm w := by
    constructor
    · intro h
      apply P.injective
      simpa using h
    rintro rfl
    exact P.apply_symm_apply _
  simpa only [g,Binary.diff,CharTwo.sub_eq_add,mul_add,mul_ite,mul_one,mul_zero,
    sum_add_distrib,hh,sum_ite_eq',mem_univ,if_true] using hp

/-- The full cost of each permutation with balanced cycles bounds all affine lengths. -/
theorem BalancedOn.bound (h : BalancedOn P d) {c : V → V → ℝ}
    {L : AddGroupSeminorm (J → 𝔽)} {X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)}
    (hs : Short c L X) :
    L (∑ v, (X v).linear (d v)) ≤ ∑ v, c v (P v) := by
  classical
  obtain ⟨a,ha⟩ := h.inputs
  let z (v : V) := X v (a v) + X (P v) (a v)
  have he : ∑ v, (X v).linear (d v) = ∑ v, z v := by
    have hr : (∑ v, X (P v) (a v)) = ∑ v, X v (a (P.symm v)) :=
      Fintype.sum_equiv P _ _ fun v => by simp
    unfold z
    rw [sum_add_distrib,hr,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← ha v,← difference (X v) _ (a (P.symm v)),add_assoc,twice,add_zero]
  have hb (S : Finset V) : L (∑ v ∈ S, z v) ≤ ∑ v ∈ S, c v (P v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [sum_insert hv,sum_insert hv]
      exact (map_add_le_add L _ _).trans (add_le_add (hs v (P v) (a v)) ih)
  rw [he]
  exact hb univ

#print axioms BalancedOn.inputs
#print axioms BalancedOn.bound

end
end RailBridge.Transport
