import OrientedCuts

namespace FractionalCuts

open Finset

variable {J V : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem fiber_sign_sum (f : V → J) (v a b : V) :
    (∑ j : J, signTurn ((univ : Finset V).filter fun w => f w = j) v a b) =
      if f v ≠ f a ∧ f v ≠ f b ∧ f a ≠ f b then -1 else 0 := by
  have hsign (j : J) : signTurn ((univ : Finset V).filter fun w => f w = j) v a b =
      (if f v = j ∧ f a ≠ j ∧ f b ≠ j then -1 else 0) +
      (if f v ≠ j ∧ f a = j ∧ f b = j then 1 else 0) := by
    simp only [signTurn, turn, atCenter, mem_filter, mem_univ, true_and]
    by_cases hv : f v = j <;> by_cases ha : f a = j <;> by_cases hb : f b = j <;>
      norm_num [hv, ha, hb]
  have hneg : (∑ j, if f v = j ∧ f a ≠ j ∧ f b ≠ j then (-1 : ℝ) else 0) =
      if f v ≠ f a ∧ f v ≠ f b then -1 else 0 := by
    rw [sum_eq_single (f v)]
    · simp [ne_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hpos : (∑ j, if f v ≠ j ∧ f a = j ∧ f b = j then (1 : ℝ) else 0) =
      if f v ≠ f a ∧ f a = f b then 1 else 0 := by
    rw [sum_eq_single (f a)]
    · simp [eq_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [hsign, sum_add_distrib]
  rw [hneg, hpos]
  by_cases hva : f v = f a <;> by_cases hvb : f v = f b <;>
    by_cases hab : f a = f b <;> norm_num [hva, hvb, hab]

theorem signTurn_complement {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (v a b : V) :
    signTurn (Sᶜ : Finset V) v a b = -signTurn S v a b := by
  simp only [signTurn, turn, atCenter, mem_compl]
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [hv, ha, hb]

#print axioms fiber_sign_sum
#print axioms signTurn_complement

end FractionalCuts
