import MatchingDecomposition

/-!
# Odd vertices and cuts

The number of odd vertices in an edge family is even.
Its sum in characteristic two records the parity of the family.
The parity of its cut count equals the parity of the number of odd vertices in the set.
-/

namespace FractionalCuts

open Finset

variable {W : Type} [Fintype W] [DecidableEq W]

theorem odd_endpoint_set {E : Type} [Fintype E] (T : E → W × W) :
    ∃ S : Finset W, Even S.card ∧ (∀ f : W → ZMod 2,
      (∑ e, (f (T e).1 + f (T e).2)) = ∑ v ∈ S, f v) ∧
      ∀ U : Finset W, Odd (U ∩ S).card ↔
        Odd (univ.filter fun e => decide ((T e).1 ∈ U) ≠ decide ((T e).2 ∈ U)).card := by
  let d (v : W) := ∑ e,
    ((if v = (T e).1 then 1 else 0) + (if v = (T e).2 then 1 else 0) : ZMod 2)
  let S := univ.filter fun v => d v ≠ 0
  have he (f : W → ZMod 2) : (∑ e, (f (T e).1 + f (T e).2)) = ∑ v ∈ S, f v := by
    calc
      _ = ∑ v, f v * d v := by
        simp only [d, mul_sum]
        rw [sum_comm (s := univ)]
        simp [mul_add, sum_add_distrib]
      _ = _ := by
        unfold S
        rw [sum_filter]
        apply sum_congr rfl
        intro v _
        have hb : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hb (d v) with h | h <;> simp [h]
  refine ⟨S, ZMod.eq_zero_iff_even.mp ?_, he, ?_⟩
  · have h := he (fun _ => 1)
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using h.symm
  intro U
  have h := he (fun v => if v ∈ U then 1 else 0)
  have hl (a b : W) : ((if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) : ZMod 2) =
      if decide (a ∈ U) ≠ decide (b ∈ U) then 1 else 0 := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [ha,hb,show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [hl,sum_boole,filter_mem_eq_inter,inter_comm S] at h
  rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,← ZMod.eq_zero_iff_even,
    ← ZMod.eq_zero_iff_even,h]

omit [DecidableEq W] in
theorem objective_of_mixture {I : Type} [Fintype I] {x : W → W → ℝ}
    {p : I → ℝ} {A : I → W → W → ℝ}
    (hmix : ∀ a b, (∑ i, p i * A i a b) = x a b) (c : W → W → ℝ) :
    ∑ i, p i * objective c (A i) = objective c x := by
  have he (a b : W) : ∑ j, p j * (c a b * A j a b) = c a b * x a b := by
    simp_rw [mul_left_comm (p _) (c a b), ← mul_sum, hmix]
  simp only [objective, mul_left_comm (p _) (1 / 2), ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [sum_comm]; simp_rw [he]

#print axioms odd_endpoint_set
#print axioms objective_of_mixture

end FractionalCuts
