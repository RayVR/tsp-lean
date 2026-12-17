import ChainWeights
import CliqueDegree

/-!
# Cut weight on a clique chain

The cut weight of the chain point is equal to the sum of the handle pieces and the leaf term.
-/

namespace CliqueChain
open Finset FractionalCuts CutObjectives

variable {h : ℕ}

/-- The cut weight of `point` is equal to the sum of all handle pieces and the leaf term. -/
theorem chain_identity (S : Finset (City h)) :
    cutWeight point S = (∑ i, piece S i) + outside S := by
  have hs := point_symm (h := h)
  rw [← objective_delta hs S]
  unfold objective
  have hsplit (f : City h → ℝ) :
      (∑ v : City h, f v) = (∑ x : Fin h × Fin 3, f (.inl x)) + ∑ t : Tooth h, f (.inr t) :=
    Fintype.sum_sum_type f
  simp_rw [hsplit]
  have hll : (∑ x : Fin h × Fin 3, ∑ y : Fin h × Fin 3,
      delta S (.inl x) (.inl y) * point (.inl x) (.inl y)) =
      ∑ i : Fin h, ∑ a : Fin 3, ∑ b : Fin 3,
        delta S (.inl (i, a)) (.inl (i, b)) * point (.inl (i, a)) (.inl (i, b)) := by
    simp_rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [point, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hlr : (∑ x : Fin h × Fin 3, ∑ t : Tooth h,
      delta S (.inl x) (.inr t) * point (.inl x) (.inr t)) =
      ∑ i : Fin h, ∑ a : Fin 3, delta S (.inl (i, a)) (.inr (port i a)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    simp only [point, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hrl : (∑ t : Tooth h, ∑ x : Fin h × Fin 3,
      delta S (.inr t) (.inl x) * point (.inr t) (.inl x)) =
      ∑ i : Fin h, ∑ a : Fin 3, delta S (.inl (i, a)) (.inr (port i a)) := by
    rw [sum_comm]
    calc
      (∑ x : Fin h × Fin 3, ∑ t : Tooth h,
          delta S (.inr t) (.inl x) * point (.inr t) (.inl x)) =
        ∑ x : Fin h × Fin 3, ∑ t : Tooth h,
          delta S (.inl x) (.inr t) * point (.inl x) (.inr t) :=
        sum_congr rfl fun x _ => sum_congr rfl fun t _ => by
          rw [delta_symm, hs (.inr t) (.inl x)]
      _ = ∑ i : Fin h, ∑ a : Fin 3, delta S (.inl (i, a)) (.inr (port i a)) := hlr
  have hrr : (∑ j : Tooth h, ∑ k : Tooth h,
      delta S (.inr j) (.inr k) * point (.inr j) (.inr k)) =
      ∑ j : Tooth h, ∑ k : Tooth h, delta S (.inr j) (.inr k) * outer j k := rfl
  rw [sum_add_distrib, sum_add_distrib, hll, hlr, hrl, hrr]
  simp only [piece, outside, sum_add_distrib, ← sum_div]
  ring

#print axioms chain_identity

end CliqueChain
