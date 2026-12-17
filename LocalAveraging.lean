import SwapSpace
import DoubleSwap

/-!
# Support for even permutations

A set supports a vector if the vector is invariant for the stabilizer of its labels.
An average on this subgroup has this property.
-/

namespace EvenMoves
open Module Equiv Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [AddCommGroup E] [Module ℝ E]

/-- The even permutations for which all specified labels are fixed points. -/
def stabilizer (S : Finset V) : Subgroup (Perm V) where
  carrier := {g | Perm.sign g = 1 ∧ ∀ i ∈ S, g i = i}
  one_mem' := ⟨map_one _,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    exact ⟨by rw [map_mul,hg,hh,one_mul],fun i hi => by rw [Perm.mul_apply,hh' i hi,hg' i hi]⟩
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    exact ⟨by rw [Perm.sign_inv,hg],fun i hi => by rw [Perm.inv_eq_iff_eq]; exact (hg' i hi).symm⟩

variable (ρ : Perm V →* Module.End ℝ E)

def Stable (S : Finset V) (U : Submodule ℝ E) : Prop :=
  ∀ g ∈ stabilizer S, ∀ x ∈ U, ρ g x ∈ U

def Local (m : ℕ) (x : E) : Prop :=
  ∃ S : Finset V, S.card ≤ m ∧ ∀ g ∈ stabilizer S, ρ g x = x

theorem average_mem {S : Finset V} {m : ℕ} (hs : S.card ≤ m) {U W : Submodule ℝ E}
    (hU : Stable ρ S U) (hlocal : ∀ x ∈ U, Local ρ m x → x ∈ W)
    (hdiff : ∀ g ∈ stabilizer S, ∀ x ∈ U, x - ρ g x ∈ W) : U ≤ W := by
  classical
  intro x hx
  let A : E := ∑ g : stabilizer S, ρ g.val x
  have hA : A ∈ U := U.sum_mem fun g _ => hU _ g.property x hx
  have hl : Local ρ m A := by
    refine ⟨S,hs,?_⟩
    intro g hg
    let y : stabilizer S := ⟨g,hg⟩
    unfold A
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft y)
    intro z
    exact (act_mul ρ g z.val x).symm
  have hc : (∑ g : stabilizer S, (x - ρ g.val x)) ∈ W :=
    W.sum_mem fun g _ => hdiff _ g.property x hx
  rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ] at hc
  have hn : (Fintype.card (stabilizer S) : ℝ) ≠ 0 := by positivity
  exact (W.smul_mem_iff hn).mp (by simpa only [A,sub_add_cancel] using W.add_mem hc (hlocal _ hA hl))

theorem double_mem {S : Finset V} {a b c d : V}
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S)
    (hn : [a,b,c,d].Nodup) :
    Equiv.swap a b * Equiv.swap c d ∈ stabilizer S := by
  refine ⟨(conjugates a b c d hn).1,?_⟩
  intro i hi
  have h₁ : i ≠ a := by rintro rfl; contradiction
  have h₂ : i ≠ b := by rintro rfl; contradiction
  have h₃ : i ≠ c := by rintro rfl; contradiction
  have h₄ : i ≠ d := by rintro rfl; contradiction
  simp [Perm.mul_apply,swap_apply_def,h₁,h₂,h₃,h₄]

#print axioms average_mem
#print axioms double_mem
end EvenMoves
