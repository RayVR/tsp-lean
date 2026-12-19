import MatchingDecomposition
import AverageRepair

/-!
# Odd vertices and the cost of a matching

The number of odd vertices in an edge family is even.
Its sum in characteristic two records the parity of the family.
A matching of minimum cost satisfies the fractional matching bound.
-/

namespace FractionalCuts

open Finset

variable {W : Type} [Fintype W] [DecidableEq W]

theorem odd_endpoint_set (T : Finset (W × W)) :
    ∃ S : Finset W, Even S.card ∧ ∀ f : W → ZMod 2,
      (∑ e ∈ T, (f e.1 + f e.2)) = ∑ v ∈ S, f v := by
  let d (v : W) := ∑ e ∈ T,
    ((if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) : ZMod 2)
  let S := univ.filter fun v => d v ≠ 0
  have he (f : W → ZMod 2) : (∑ e ∈ T, (f e.1 + f e.2)) = ∑ v ∈ S, f v := by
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
  refine ⟨S, ZMod.eq_zero_iff_even.mp ?_, he⟩
  have h := he (fun _ => 1)
  simpa [show (1 : ZMod 2) + 1 = 0 by decide] using h.symm

theorem cheap_matching_atom {x : W → W → ℝ} (hx : OddMatching.Point x)
    (c : W → W → ℝ) :
    ∃ A, OddMatching.Atom A ∧ objective c A ≤ objective c x := by
  obtain ⟨I, _, p, A, hp, h1, hA, hmix⟩ := hx.mixture
  obtain ⟨i, hi⟩ := AverageRepair.exists_le_weighted_average
    (f := fun i => objective c (A i)) hp h1
  refine ⟨A i, hA i, hi.trans_eq ?_⟩
  have he (a b : W) : ∑ j, p j * (c a b * A j a b) = c a b * x a b := by
    simp_rw [mul_left_comm (p _) (c a b), ← mul_sum, hmix]
  simp only [objective, mul_left_comm (p _) (1 / 2), ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [sum_comm]; simp_rw [he]

#print axioms odd_endpoint_set
#print axioms cheap_matching_atom

end FractionalCuts
