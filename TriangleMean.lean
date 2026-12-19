import TriangleCoin

/-!
# Edge probabilities in a triangle cover

A change of all binary choices interchanges the two uses of each edge.
The probability of an odd edge is one half.
An edge is available for a double copy with probability one third.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {k : ℕ} {D : Fin (3*k) → Finset I}

theorem total_law (hk : 0 < k) :
    ∑ x : Fin (3*k) × (I → Bool), law x = 1 := by
  have ht : 0 < Fintype.card (Fin (3*k) × (I → Bool)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    positivity
  simp only [law,sum_const,card_univ,nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast ht.ne')

theorem mark_mass (hk : 0 < k)
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k) (i : I) :
    ∑ x : Fin (3*k) × (I → Bool), law x * (if i ∈ D x.1 then (1 : ℝ) else 0) = 1/3 := by
  simp only [law,← mul_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  change _ * (∑ _o : I → Bool, ∑ j, if i ∈ D j then (1 : ℝ) else 0) = _
  rw [sum_const,card_univ,nsmul_eq_mul]
  rw [Finset.sum_boole,hfreq,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have ht : 0 < (Fintype.card (I → Bool) : ℝ) := by positivity
  have hu : 0 < (k : ℝ) := by positivity
  field_simp
  ring

theorem paired_mean
    (f : Fin (3*k) × (I → Bool) → ℝ) :
    (∑ x, law x * (f x + f (x.1,fun i => !x.2 i))) = 2 * ∑ x, law x * f x := by
  let e : Equiv.Perm (Fin (3*k) × (I → Bool)) :=
    Function.Involutive.toPerm (fun x => (x.1,fun i => !x.2 i)) (by
      intro x
      simp)
  simp only [mul_add,sum_add_distrib,two_mul]
  congr 1
  exact Equiv.sum_comp e (fun x => law x * f x)

omit [Fintype I] in
theorem odd_compl (R : Equiv.Perm (I × Bool)) (D : Finset I) (o : I → Bool) (p : I × Bool) :
    oddBit R D (fun i => !o i) p = !oddBit R D o p := by
  dsimp [oddBit,active]
  cases o (mark R D p).1 <;> cases (mark R D p).2 <;>
    cases decide ((R (R p)).1 ∈ D) <;> rfl

theorem balanced_mean (hk : 0 < k) (g : Fin (3*k) × (I → Bool) → Bool)
    (hc : ∀ x, g (x.1,fun i => !x.2 i) = !g x) :
    (∑ x, if g x then law x else 0) = 1/2 := by
  let f (x) : ℝ := if g x then 1 else 0
  have hf (x) : f x + f (x.1,fun i => !x.2 i) = 1 := by
    dsimp only [f]
    rw [hc]
    cases g x <;> norm_num
  have h := paired_mean f
  simp_rw [hf,mul_one,total_law hk] at h
  simpa [f,mul_ite] using (show ∑ x, law x * f x = 1/2 by linarith)

theorem available_mean (hk : 0 < k)
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (R : Equiv.Perm (I × Bool)) (p : I × Bool)
    (φ : Fin (3*k) × (I → Bool) → I → Bool)
    (hc : ∀ x i, φ (x.1,fun j => !x.2 j) i = !φ x i) :
    (∑ x, law x * (if available R (D x.1) (φ x) p then (1 : ℝ) else 0)) = 1/3 := by
  have h₁ := total_law (I := I) hk
  have h₂ := mark_mass hk hfreq (R (R p)).1
  let g (x : Fin (3*k) × (I → Bool)) : ℝ := if available R (D x.1) (φ x) p then 1 else 0
  have hg (x) : g x + g (x.1,fun i => !x.2 i) =
      1 - (if (R (R p)).1 ∈ D x.1 then 1 else 0) := by
    dsimp only [g,available,active]
    rw [hc]
    cases φ x (mark R (D x.1) p).1 <;> cases (mark R (D x.1) p).2 <;>
      by_cases h : (R (R p)).1 ∈ D x.1 <;> norm_num [h]
  have hg' := paired_mean g
  simp_rw [hg,mul_sub,mul_one,sum_sub_distrib] at hg'
  change (∑ x, law x * g x) = 1/3
  linarith

#print axioms total_law
#print axioms balanced_mean
#print axioms available_mean

end
end CutParityLaw.Triangles
