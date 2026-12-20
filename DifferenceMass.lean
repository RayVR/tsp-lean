import PaletteMean

/-!
# Mean mass of symmetric differences

Each edge is in the same fraction of the sets in a finite family.
For one edge, the mean indicator on the symmetric difference of two sets is `2 * (k - 1) / k^2`.
Half of the mean weight of the symmetric difference is the product of `(k - 1) / k^2` and the total weight.
-/

namespace RailBridge

open Finset

theorem difference_mass {J E : Type} [Fintype J] [Nonempty J] [DecidableEq E]
    (M : J → Finset E) {k : ℕ} (hk : 0 < k)
    (hf : ∀ e, k * (univ.filter fun j => e ∈ M j).card = Fintype.card J) (e : E) :
    (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
      (if e ∈ symmDiff (M x.1) (M x.2) then (1 : ℝ) else 0)) =
        2 * ((k : ℝ) - 1) / (k : ℝ)^2 := by
  let ind : J → ℝ := fun j => if e ∈ M j then 1 else 0
  have hind (a b : J) :
      (if e ∈ symmDiff (M a) (M b) then (1 : ℝ) else 0) =
        ind a + ind b - 2 * ind a * ind b := by
    by_cases ha : e ∈ M a <;> by_cases hb : e ∈ M b <;>
      simp [ind, Finset.mem_symmDiff, ha, hb]
    norm_num
  have hsum : ∑ j : J, ind j = ((univ.filter fun j => e ∈ M j).card : ℝ) := by
    simp [ind, sum_boole]
  have hcard : (k : ℝ) * (∑ j : J, ind j) = (Fintype.card J : ℝ) := by
    rw [hsum]
    exact_mod_cast hf e
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hk' : (k : ℝ) ≠ 0 := by
    exact_mod_cast hk.ne'
  rw [← mul_sum, Fintype.sum_prod_type]
  have hdouble :
      (∑ a : J, ∑ b : J, if e ∈ symmDiff (M a) (M b) then (1 : ℝ) else 0) =
        2 * (Fintype.card J : ℝ) * (∑ j : J, ind j) -
          2 * (∑ j : J, ind j) * (∑ j : J, ind j) := by
    simp_rw [hind, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, ← mul_sum]
    ring
  rw [hdouble, Fintype.card_prod, Nat.cast_mul, one_div_mul_eq_div,
    div_eq_div_iff (mul_ne_zero hJ hJ) (pow_ne_zero 2 hk'), ← hcard]
  ring

theorem difference_cost {J E : Type} [Fintype J] [Nonempty J] [DecidableEq E] [Fintype E]
    (M : J → Finset E) {k : ℕ} (hk : 0 < k)
    (hf : ∀ e, k * (univ.filter fun j => e ∈ M j).card = Fintype.card J) (w : E → ℝ) :
    (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
      ((∑ e ∈ symmDiff (M x.1) (M x.2), w e) / 2)) =
        ((k : ℝ) - 1) / (k : ℝ)^2 * ∑ e, w e := by
  have hterm (x : J × J) :
      (1 / (Fintype.card (J × J) : ℝ)) * ((∑ e ∈ symmDiff (M x.1) (M x.2), w e) / 2) =
        ∑ e : E, ((1 / (Fintype.card (J × J) : ℝ)) *
          (if e ∈ symmDiff (M x.1) (M x.2) then (1 : ℝ) else 0)) * (w e / 2) := by
    have h1 : (∑ e ∈ symmDiff (M x.1) (M x.2), w e) =
        ∑ e : E, (if e ∈ symmDiff (M x.1) (M x.2) then (1 : ℝ) else 0) * w e := by
      simp [ite_mul, sum_ite_mem]
    have h2 (a b : ℝ) : a * (b / 2) = (a / 2) * b := by ring
    rw [h1, h2, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hterm]
  rw [sum_comm]
  have hmass (e : E) :
      (∑ x : J × J, ((1 / (Fintype.card (J × J) : ℝ)) *
        (if e ∈ symmDiff (M x.1) (M x.2) then (1 : ℝ) else 0)) * (w e / 2)) =
          ((k : ℝ) - 1) / (k : ℝ)^2 * w e := by
    rw [← sum_mul, difference_mass M hk hf e]
    ring
  simp_rw [hmass, ← mul_sum]

#print axioms difference_mass
#print axioms difference_cost

end RailBridge
