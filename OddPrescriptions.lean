import CycleResidue

/-!
# Prescribe many tests on a binary family of linear maps

Count pairs of a parameter and a kernel vector. An injective map
contributes one pair and a singular map contributes an even number.
A minimal set of tests with an odd count permits all assignments.
-/

namespace RailBridge.Binary
open Finset
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
    [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

omit [AddCommGroup V] [Module 𝔽 V] in
/-- If a set of tests can isolate one point of the support, a
minimal set with an odd sum has an odd sum at each assignment. -/
private theorem odd_assignments (a : I → V → 𝔽) (g : V → 𝔽)
    (o : V) (ho : g o ≠ 0) (ha : ∀ x, (∀ i, a i x = a i o) → x = o) :
    ∃ S : Finset I, ∀ b : I → 𝔽, (∑ x, g x * ∏ i ∈ S, (1 + a i x + b i)) ≠ 0 := by
  let P (S : Finset I) (b : I → 𝔽) := ∑ x, g x * ∏ i ∈ S, (1 + a i x + b i)
  let A := univ.filter fun S => ∃ b, P S b ≠ 0
  have hA (S) : S ∈ A ↔ ∃ b, P S b ≠ 0 := by simp [A]
  have hall : (univ : Finset I) ∈ A := by
    refine (hA _).mpr ⟨fun i => a i o,?_⟩
    unfold P
    rw [sum_eq_single_of_mem o (mem_univ _)]
    · simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero,prod_const_one,mul_one] using ho
    intro x _ hx
    obtain ⟨i,hi⟩ := not_forall.mp (mt (ha x) hx)
    rw [prod_eq_zero (mem_univ i) ((show ∀ r s : 𝔽, r ≠ s → 1 + r + s = 0 by decide) _ _ hi),
      mul_zero]
  obtain ⟨S,hs,hmin⟩ := exists_min_image A Finset.card ⟨univ,hall⟩
  obtain ⟨c,hc⟩ := (hA S).mp hs
  have hflip (i) (hi : i ∈ S) (b d : I → 𝔽) (hbd : ∀ j ∈ S.erase i, b j = d j) :
      P S b = P S d := by
    have hz : P (S.erase i) b = 0 := by
      by_contra hn
      exact not_le_of_gt (card_erase_lt_of_mem hi) (hmin _ ((hA _).mpr ⟨b,hn⟩))
    apply sub_eq_zero.mp
    calc
      _ = (b i - d i) * P (S.erase i) b := by
        unfold P
        rw [← sum_sub_distrib,mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have heq : (∏ j ∈ S.erase i, (1 + a j x + b j)) =
            ∏ j ∈ S.erase i, (1 + a j x + d j) :=
          prod_congr rfl fun j hj => by rw [hbd j hj]
        rw [← mul_prod_erase S (fun j => 1 + a j x + b j) hi,
          ← mul_prod_erase S (fun j => 1 + a j x + d j) hi,heq]
        ring
      _ = 0 := by rw [hz,mul_zero]
  refine ⟨S,fun b => ?_⟩
  have ht (T : Finset I) (hT : T ⊆ S) : P S (fun i => if i ∈ T then b i else c i) = P S c := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      obtain ⟨hi',ht⟩ := insert_subset_iff.mp hT
      refine Eq.trans (hflip i hi' _ _ ?_) (ih ht)
      exact fun j hj => by simp [(mem_erase.mp hj).1]
  have he : P S b = P S (fun i => if i ∈ S then b i else c i) := by
    refine sum_congr rfl fun x _ => congrArg (g x * ·) (prod_congr rfl ?_)
    exact fun i hi => by simp [hi]
  exact fun h => hc ((he.trans (ht S Subset.rfl)).symm.trans h)

/-- The family is affine in the parameter and linear in the kernel
vector. The tests can be any linear coordinates that separate points.
The cardinal bound allows redundant tests. -/
theorem free_tests (A : V → W → W) (ha : ∀ x p q, A x (p+q) = A x p + A x q)
    (hb : ∀ x y p, A (x+y) p = A x p + A y p - A 0 p) (h₀ : Function.Injective (A 0))
    (a : I → V → 𝔽) (hl : ∀ i x y, a i (x+y) = a i x + a i y)
    (hs : ∀ x, (∀ i, a i x = 0) → x = 0) :
    ∃ S : Finset I, Fintype.card V ≤ Fintype.card W * 2^S.card ∧
      (∃ p, Function.Injective (fun x => (A x p - A 0 p,fun i : S => a i x))) ∧
      ∀ b : I → 𝔽, ∃ x, Function.Injective (A x) ∧ ∀ i ∈ S, a i x = b i := by
  let g (x) : 𝔽 := ∑ p, if A x p = 0 then 1 else 0
  have h0 (x) : A x 0 = 0 := by simpa using (ha x 0 0).symm
  have hg : g 0 ≠ 0 := by
    unfold g
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [h0]
    exact fun p _ hp => if_neg fun he => hp (h₀ (he.trans (h0 0).symm))
  obtain ⟨S,hS⟩ := odd_assignments a g 0 hg (by
    intro x hx
    exact hs x fun i => (hx i).trans (by simpa using (hl i 0 0).symm))
  obtain ⟨p,hp⟩ : ∃ p, Function.Injective (fun x => (A x p - A 0 p,fun i : S => a i x)) := by
    apply Classical.byContradiction
    intro hn
    apply hS 0
    simp only [g,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun p _ => ?_
    let L : V → W × (S → 𝔽) := fun x => (A x p - A 0 p,fun i => a i x)
    have hadd (x y) : L (x+y) = L x + L y := by
      refine Prod.ext ?_ (funext fun i => hl _ _ _)
      simp only [L,hb,Prod.fst_add]
      abel
    apply cancel_sum L hadd (fun hi => hn ⟨p,hi⟩)
    intro x y h
    have he : A x p = A y p := sub_left_inj.mp (congrArg Prod.fst h)
    rw [he]
    refine congrArg (_ * ·) (prod_congr rfl ?_)
    intro i hi
    have := congrFun (congrArg Prod.snd h) ⟨i,hi⟩
    change a i x = a i y at this
    rw [this]
  have hh := Fintype.card_le_of_injective _ hp
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_coe] at hh
  refine ⟨S,hh,⟨p,hp⟩,fun b => ?_⟩
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (hS b)
  refine ⟨x,?_,fun i hi => ?_⟩
  · intro y z he
    refine Classical.byContradiction fun hn => ?_
    have hg' : g x = 0 := cancel_sum (A x) (ha x) (fun hi => hn (hi he)) _
      (fun p q h => by rw [h])
    exact hx (by rw [hg',zero_mul])
  refine Classical.byContradiction fun hn => ?_
  have hz := (show ∀ r s : 𝔽, r ≠ s → 1 + r + s = 0 by decide) _ _ hn
  exact hx (by rw [prod_eq_zero hi hz,mul_zero])

#print axioms free_tests
end
end RailBridge.Binary
