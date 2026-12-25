import CycleResidue
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The sum of the parameters that give an injective map

Let B be alternating over the binary field. For a linear map T
count the parameters x for which T + B x is injective.
The count is even. In equal dimensions the sum of these parameters
is linear in T and vanishes on the image of B.
-/

namespace RailBridge.Binary
open Finset Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    [AddCommGroup W] [Module 𝔽 W] [Fintype W]
    (B : V →ₗ[𝔽] V →ₗ[𝔽] W) (halt : ∀ x, B x x = 0) [Nontrivial V]

omit [Nontrivial V] [Fintype W] in
private theorem kernel_count (L : V →ₗ[𝔽] W) (c : 𝔽) :
    (if Function.Injective L then c else 0) = ∑ p, if L p = 0 then c else 0 := by
  by_cases hi : Function.Injective L
  · rw [if_pos hi,sum_eq_single_of_mem 0 (mem_univ _)]
    · simp
    exact fun p _ hp => if_neg fun he => hp (hi (he.trans (map_zero L).symm))
  rw [if_neg hi]
  exact (cancel_sum L (map_add L) hi _ (fun x y he => by rw [he])).symm

include halt in
omit [Fintype W] in
/-- The diagonal gives a nonzero kernel vector in each inner sum. -/
theorem alternating_even (T : V →ₗ[𝔽] W) :
    (∑ x, if Function.Injective (T + B x) then 1 else 0 : 𝔽) = 0 := by
  simp_rw [kernel_count]
  rw [sum_comm]
  refine sum_eq_zero fun p _ => ?_
  have hn : ¬Function.Injective (fun x => B x p) := by
    intro hi
    by_cases hp : p = 0
    · obtain ⟨z,hz⟩ := exists_ne (0 : V)
      exact hz (hi (by simp [hp]))
    exact hp (hi (by simp [halt]))
  apply cancel_sum (fun x => B x p) (by simp) hn
  intro x y he
  simp only [LinearMap.add_apply,he]

include halt in
omit [Fintype W] in
/-- If the initial map is injective, a nonzero change keeps it injective. -/
theorem alternating_partner (T : V →ₗ[𝔽] W) (hT : Function.Injective T) :
    ∃ x : V, x ≠ 0 ∧ Function.Injective (T + B x) := by
  by_contra! h
  have hh := alternating_even B halt T
  rw [sum_eq_single_of_mem 0 (mem_univ _)
    (fun x _ hx => if_neg (h x hx))] at hh
  simp [hT] at hh

include halt in
omit [Fintype V] [Fintype W] in
private theorem diagonal_kernel (x : V) : ¬Function.Injective (B x) := by
  intro hi
  have hx := hi ((halt x).trans (map_zero (B x)).symm)
  obtain ⟨y,hy⟩ := exists_ne (0 : V)
  exact hy (hi (by simp [hx]))

include halt in
/-- One linear map tests the parity of each parameter comparison.
It is constant on each coset of the image of B. -/
theorem alternating_sum (hc : Fintype.card V = Fintype.card W) :
    ∃ Z : (V →ₗ[𝔽] W) →ₗ[𝔽] V, (∀ y, Z (B y) = 0) ∧
      ∀ T, Z T = ∑ x, if Function.Injective (T + B x) then x else 0 := by
  let Z (T : V →ₗ[𝔽] W) : V := ∑ x, if Function.Injective (T + B x) then x else 0
  have hz (y) : Z (B y) = 0 := by
    simp only [Z,← map_add,if_neg (diagonal_kernel B halt _),sum_const_zero]
  have hzero : Z 0 = 0 := by simpa using hz 0
  have hlin (a : Dual 𝔽 V) (T : V →ₗ[𝔽] W) :
      a (Z T) = ∑ p, paritySum (fun x => B x p) a (T p) := by
    simp only [Z,map_sum,apply_ite a,map_zero,kernel_count,paritySum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
    have ht : T x + T x = 0 := by
      simpa [add_smul] using
        congrArg (fun c : 𝔽 => c • T x) (show (1 : 𝔽) + 1 = 0 by decide)
    rw [LinearMap.add_apply,add_comm,← ht,add_left_inj]
  have hadd (T U : V →ₗ[𝔽] W) : Z (T+U) = Z T + Z U := by
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff 𝔽]
    intro a
    have he : a (Z 0) + a (Z U) = a (Z T) + a (Z (T+U)) := by
      simp only [hlin,← sum_add_distrib,LinearMap.zero_apply,LinearMap.add_apply]
      apply sum_congr rfl
      intro p _
      simpa only [add_zero] using
        translate_sum hc (fun x => B x p) (by simp) a (map_add a) (U p) (T p) 0
    rw [hzero,map_zero,zero_add] at he
    rw [map_sub,map_add,he,← add_assoc,CharTwo.add_self_eq_zero,zero_add,sub_self]
  exact ⟨{ toFun := Z
           map_add' := hadd
           map_smul' := by
             intro c T
             rcases (show ∀ x : 𝔽, x = 0 ∨ x = 1 by decide) c with rfl|rfl <;> simp [hzero] },
    hz,fun _ => rfl⟩

include halt in
omit [Fintype W] in
/-- For a test a, sum the test values of all successful parameters.
If the sum is one, each value occurs. If zero is a successful
parameter, some other successful parameter attains the sum. -/
theorem alternating_choice (T : V →ₗ[𝔽] W) (a : Dual 𝔽 V) :
    let s := ∑ x, if Function.Injective (T + B x) then x else 0
    (a s ≠ 0 → ∀ b, ∃ x, Function.Injective (T + B x) ∧ a x = b) ∧
    (Function.Injective T → ∃ x ≠ 0, Function.Injective (T + B x) ∧ a x = a s) := by
  intro s
  let g (x : V) (b : 𝔽) := if Function.Injective (T + B x) then a x + b else 0
  have he (b) : ∑ x, g x b = a s := by
    have hh := congrArg (· * b) (alternating_even B halt T)
    simp only [sum_mul,ite_mul,one_mul,zero_mul] at hh
    simp only [g,ite_add_zero,sum_add_distrib,hh,add_zero,s,map_sum,apply_ite a,map_zero]
  constructor
  · intro hn b
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero ((he (b+1)).trans_ne hn)
    by_cases hi : Function.Injective (T + B x)
    · exact ⟨x,hi,(show ∀ i j : 𝔽, i+(j+1) ≠ 0 → i = j by decide) _ _
        (by simpa [g,hi] using hx)⟩
    simp [g,hi] at hx
  intro hT
  by_contra! hn
  have hh := he (a s + 1)
  rw [sum_eq_single_of_mem 0 (mem_univ _)] at hh
  · simp [g,hT] at hh
  intro x _ hx
  unfold g
  split
  · next hi => exact (show ∀ i j : 𝔽, i ≠ j → i+(j+1) = 0 by decide) _ _ (hn x hx hi)
  rfl

#print axioms alternating_partner
#print axioms alternating_sum
#print axioms alternating_choice

end
end RailBridge.Binary
