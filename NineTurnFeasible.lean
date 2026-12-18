import NineTurnData

open scoped BigOperators

namespace NineTurns

open Finset FractionalCuts

private theorem weight_cut (S : Finset (Fin 9))
    (hS : S.Nonempty) (hne : S ≠ Finset.univ) :
    6 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, weight i j := by
  have h : ∀ T : Finset (Fin 9), T.Nonempty → T ≠ Finset.univ →
      6 ≤ ∑ i ∈ T, ∑ j ∈ Tᶜ, weight i j := by
    decide +kernel
  exact h S hS hne

theorem feasible : SubtourFeasible x := by
  refine
    { symm := ?_
      diag_zero := ?_
      nonneg := ?_
      degree_two := ?_
      subtour := ?_ }
  · intro a b
    have h : ∀ i j : Fin 9, weight i j = weight j i := by decide +kernel
    simp only [x, h]
  · intro a
    have h : ∀ i : Fin 9, weight i i = 0 := by decide +kernel
    simp [x, h]
  · intro a b
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro a
    have hrow : ∀ i : Fin 9, ∑ j, weight i j = 6 := by decide +kernel
    have hd : ∀ i : Fin 9, weight i i = 0 := by decide +kernel
    have hxrow : ∑ j, x a j = 2 := by
      rw [show (∑ j, x a j) = (∑ j, (weight a j : ℝ)) / 3 by
        simp [x, Finset.sum_div]]
      rw [← Nat.cast_sum, hrow]
      norm_num
    rw [degree, cutWeight, crossWeight]
    simp only [sum_singleton, compl_singleton, sum_erase]
    rw [← hxrow, ← sum_erase_add univ (fun j => x a j) (mem_univ a)]
    simp [x, hd]
  · intro S hS hne
    have h := weight_cut S hS hne
    have hcast : (6 : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Sᶜ, weight i j : ℕ) := by
      exact_mod_cast h
    have hscale : cutWeight x S =
        (∑ i ∈ S, ∑ j ∈ Sᶜ, weight i j : ℕ) / (3 : ℝ) := by
      simp [cutWeight, crossWeight, x, ← Finset.sum_div, Nat.cast_sum]
    rw [hscale]
    norm_num at hcast ⊢
    linarith

theorem cost_metric :
    (∀ a, cost a a = 0) ∧
    (∀ a b, cost a b = cost b a) ∧
    (∀ a b, 0 ≤ cost a b) ∧
    ∀ a b d, cost a d ≤ cost a b + cost b d := by
  have hd : ∀ a : Fin 9, distance a a = 0 := by decide +kernel
  have hs : ∀ a b : Fin 9, distance a b = distance b a := by decide +kernel
  have ht : ∀ a b d : Fin 9, distance a d ≤ distance a b + distance b d := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp only [cost]
    exact_mod_cast hd a
  · intro a b
    simp only [cost]
    exact_mod_cast hs a b
  · intro a b
    exact Nat.cast_nonneg _
  · intro a b d
    simp only [cost]
    exact_mod_cast ht a b d

theorem cost_x : objective cost x = 44 / 3 := by
  have h : ∑ a : Fin 9, ∑ b : Fin 9, distance a b * weight a b = 88 := by
    decide +kernel
  rw [show objective cost x =
      (1 / 2 : ℝ) * ((∑ a : Fin 9, ∑ b : Fin 9,
        distance a b * weight a b : ℕ) : ℝ) / 3 by
    simp [objective, cost, x, div_eq_mul_inv, Finset.mul_sum,
      Finset.sum_mul, Nat.cast_sum, Nat.cast_mul]
    ring]
  rw [h]
  norm_num

#print axioms NineTurns.feasible
#print axioms NineTurns.cost_metric
#print axioms NineTurns.cost_x

end NineTurns
