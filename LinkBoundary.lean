import CircleLinks
import Mathlib.Data.ZMod.Basic

/-!
# Boundary and cost of linked edges

This file shows the boundary identity and a cost bound for `linkedEdges`.
Each square in `S` replaces two heavy sides with two light sides that have the same endpoints.
The cost bound subtracts the deleted heavy sides in `D` and does not subtract the heavy sides in `S`.
-/

namespace FundamentalMatch

open Finset

private lemma heavySlots_sum_add {I α : Type} [Fintype I] [DecidableEq I] [AddCommMonoid α]
    (S : Finset I) (D : Finset (I × Bool)) (hDS : ∀ x ∈ D, x.1 ∉ S) (g : I × Bool → α) :
    (∑ x : ↥(heavySlots S D), g x.val) + (∑ x ∈ D, g x) =
      ∑ x ∈ univ.filter (fun x : I × Bool => x.1 ∉ S), g x := by
  have hsub : D ⊆ univ.filter fun x : I × Bool => x.1 ∉ S := by
    intro x hx
    simp [hDS x hx]
  have hsdiff : (univ.filter fun x : I × Bool => x.1 ∉ S) \ D = heavySlots S D := by
    ext x
    simp [heavySlots]
  rw [sum_coe_sort (heavySlots S D) g, ← hsdiff]
  exact sum_sdiff hsub

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  change (0 : ZMod 2) * a = 0
  exact zero_mul a

theorem matching_boundary {W E : Type} [Fintype W] [Fintype E]
    {M : W → W} (hM : IsMatching M) (m : E → W × W)
    (hm : ∀ c : W → W → ℝ, (∀ p q, c p q = c q p) →
      (∑ e, c (m e).1 (m e).2) = (∑ p, c p (M p)) / 2)
    (f : W → ZMod 2) :
    (∑ e : E, (f (m e).1 + f (m e).2)) = ∑ p : W, f p := by
  have hreal := hm (fun p q => ((f p).val : ℝ) + ((f q).val : ℝ)) (fun p q => add_comm _ _)
  have hMsum : (∑ p : W, ((f (M p)).val : ℝ)) = ∑ p : W, ((f p).val : ℝ) :=
    Equiv.sum_comp hM.1.toPerm (fun p => ((f p).val : ℝ))
  have hrhs : (∑ p : W, (((f p).val : ℝ) + ((f (M p)).val : ℝ))) / 2 =
      ∑ p : W, ((f p).val : ℝ) := by
    rw [sum_add_distrib, hMsum]
    ring
  rw [hrhs] at hreal
  have hnat : (∑ e : E, ((f (m e).1).val + (f (m e).2).val)) = ∑ p : W, (f p).val := by
    apply (Nat.cast_inj (R := ℝ)).mp
    simpa only [Nat.cast_sum, Nat.cast_add] using hreal
  have hmod := congrArg (Nat.cast (R := ZMod 2)) hnat
  simpa only [Nat.cast_sum, Nat.cast_add, ZMod.natCast_zmod_val] using hmod

/-- The sum of endpoint values on `linkedEdges` is equal to the sum on `D` and `T`. -/
theorem link_boundary {I W E : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype E]
    (v : (I × Bool × Bool) ≃ W) {M : W → W} (hM : IsMatching M)
    (m : E → W × W)
    (hm : ∀ c : W → W → ℝ, (∀ p q, c p q = c q p) →
      (∑ e, c (m e).1 (m e).2) = (∑ p, c p (M p)) / 2)
    (S T : Finset I) (D : Finset (I × Bool)) (hDS : ∀ x ∈ D, x.1 ∉ S)
    (b : ↥T → W × W) (f : W → ZMod 2) :
    (∑ e, (f (linkedEdges v m S T D b e).1 + f (linkedEdges v m S T D b e).2)) =
      (∑ x ∈ D, (f (v (x.1,x.2,false)) + f (v (x.1,x.2,true)))) +
      ∑ i : ↥T, (f (b i).1 + f (b i).2) := by
  let heavy (x : I × Bool) : ZMod 2 := f (v (x.1, x.2, false)) + f (v (x.1, x.2, true))
  let light (i : I) (d : Bool) : ZMod 2 := f (v (i, false, d)) + f (v (i, true, d))
  have hH :
      (∑ x : ↥(heavySlots S D), heavy x.val) + (∑ x ∈ D, heavy x) =
        ∑ i : I, if i ∉ S then ∑ t : Bool, heavy (i, t) else 0 := by
    rw [heavySlots_sum_add S D hDS heavy, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hL :
      (∑ x : ↥S × Bool, light x.1.val x.2) =
        ∑ i : I, if i ∈ S then ∑ d : Bool, light i d else 0 := by
    rw [Fintype.sum_prod_type, sum_coe_sort S (fun i => ∑ d : Bool, light i d),
      ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hSq :
      ((∑ x : ↥(heavySlots S D), heavy x.val) + (∑ x ∈ D, heavy x)) +
        (∑ x : ↥S × Bool, light x.1.val x.2) = ∑ p : W, f p := by
    rw [hH, hL, ← sum_add_distrib, ← Equiv.sum_comp v f]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, not_true_eq_false, ↓reduceIte, zero_add, light, Fintype.sum_bool]
      abel
    · simp only [hi, not_false_eq_true, ↓reduceIte, add_zero, heavy, Fintype.sum_bool]
      abel
  have hBC :
      (∑ x : ↥(heavySlots S D), heavy x.val) + (∑ x : ↥S × Bool, light x.1.val x.2) =
        (∑ p : W, f p) + ∑ x ∈ D, heavy x := by
    calc
      (∑ x : ↥(heavySlots S D), heavy x.val) + (∑ x : ↥S × Bool, light x.1.val x.2)
          = (((∑ x : ↥(heavySlots S D), heavy x.val) + (∑ x ∈ D, heavy x)) +
              (∑ x : ↥S × Bool, light x.1.val x.2)) + ∑ x ∈ D, heavy x := by
            rw [add_right_comm (∑ x : ↥(heavySlots S D), heavy x.val) (∑ x ∈ D, heavy x),
              add_assoc, zmod2_add_self, add_zero]
      _ = (∑ p : W, f p) + ∑ x ∈ D, heavy x := by rw [hSq]
  have hM' := matching_boundary hM m hm f
  simp only [linkedEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  change (∑ e : E, (f (m e).1 + f (m e).2)) +
      ((∑ x : ↥(heavySlots S D), heavy x.val) +
      ((∑ x : ↥S × Bool, light x.1.val x.2) + ∑ i : ↥T, (f (b i).1 + f (b i).2))) =
      (∑ x ∈ D, heavy x) + ∑ i : ↥T, (f (b i).1 + f (b i).2)
  calc
    (∑ e : E, (f (m e).1 + f (m e).2)) +
        ((∑ x : ↥(heavySlots S D), heavy x.val) +
        ((∑ x : ↥S × Bool, light x.1.val x.2) + ∑ i : ↥T, (f (b i).1 + f (b i).2)))
        = ((∑ e : E, (f (m e).1 + f (m e).2)) +
          ((∑ x : ↥(heavySlots S D), heavy x.val) + (∑ x : ↥S × Bool, light x.1.val x.2))) +
          ∑ i : ↥T, (f (b i).1 + f (b i).2) := by abel
    _ = ((∑ p : W, f p) + ((∑ p : W, f p) + ∑ x ∈ D, heavy x)) +
          ∑ i : ↥T, (f (b i).1 + f (b i).2) := by rw [hM', hBC]
    _ = (((∑ p : W, f p) + ∑ p : W, f p) + ∑ x ∈ D, heavy x) +
          ∑ i : ↥T, (f (b i).1 + f (b i).2) := by abel
    _ = (∑ x ∈ D, heavy x) + ∑ i : ↥T, (f (b i).1 + f (b i).2) := by
          rw [zmod2_add_self, zero_add]

/-- The cost of `linkedEdges` is not more than the budget with savings on `D`. -/
theorem link_budget {I W E : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype E]
    (v : (I × Bool × Bool) ≃ W) {M : W → W} (m : E → W × W)
    (S T : Finset I) (D : Finset (I × Bool)) (hDS : ∀ x ∈ D, x.1 ∉ S)
    (b : ↥T → W × W) (c : W → W → ℝ) (hn : ∀ x y, 0 ≤ c x y)
    (hm : (∑ e, c (m e).1 (m e).2) = (∑ p, c p (M p)) / 2) :
    (∑ e, c (linkedEdges v m S T D b e).1 (linkedEdges v m S T D b e).2) ≤
      (∑ p, c p (M p)) / 2 +
      (∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) -
      (∑ x ∈ D, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) +
      (∑ i ∈ S, ∑ d, c (v (i,false,d)) (v (i,true,d))) +
      ∑ i : ↥T, c (b i).1 (b i).2 := by
  let h (x : I × Bool) : ℝ := c (v (x.1, x.2, false)) (v (x.1, x.2, true))
  have hH_eq := heavySlots_sum_add S D hDS h
  have hH_le :
      (∑ x ∈ univ.filter (fun x : I × Bool => x.1 ∉ S), h x) ≤ ∑ x : I × Bool, h x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hn _ _
  have hswitch :
      (∑ x : ↥S × Bool, c (v (x.1.val, false, x.2)) (v (x.1.val, true, x.2))) =
        ∑ i ∈ S, ∑ d, c (v (i, false, d)) (v (i, true, d)) := by
    rw [Fintype.sum_prod_type]
    exact sum_coe_sort S fun i => ∑ d, c (v (i, false, d)) (v (i, true, d))
  simp only [linkedEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hm, hswitch]
  change (∑ p, c p (M p)) / 2 +
      ((∑ x : ↥(heavySlots S D), h x.val) +
      ((∑ i ∈ S, ∑ d, c (v (i, false, d)) (v (i, true, d))) +
      ∑ i : ↥T, c (b i).1 (b i).2)) ≤
      (∑ p, c p (M p)) / 2 + (∑ x : I × Bool, h x) - (∑ x ∈ D, h x) +
      (∑ i ∈ S, ∑ d, c (v (i, false, d)) (v (i, true, d))) +
      ∑ i : ↥T, c (b i).1 (b i).2
  linarith

#print axioms link_boundary
#print axioms link_budget

end FundamentalMatch
