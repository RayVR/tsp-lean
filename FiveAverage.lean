import SwitchPrice

/-!
# Average local charge on matchings

Each port of a pentagon occurs in not more than half of the matchings.
This bounds the mean charge by two thirds of the total price of the pentagon.

When each rail occurs in one third of the matchings or less, the same average argument includes the rail costs.
-/

namespace CircuitSwitch

open Finset

theorem price_mean {J : Type} [Fintype J] (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i)
    (a : J → Fin 5) (ha : ∀ i, 2 * (univ.filter fun j => a j = i).card ≤ Fintype.card J) :
    3 * (∑ j, charge (price s (a j) false) (price s (a j) true)) ≤
      (Fintype.card J : ℝ) * (2 * ∑ i, s i) := by
  let f : Fin 5 → ℝ := fun i =>
    3 * charge (price s i false) (price s i true) - 2 * ∑ k, s k
  suffices h : (∑ j, f (a j)) ≤ 0 by
    have hsum : (∑ j, f (a j)) =
        3 * (∑ j, charge (price s (a j) false) (price s (a j) true)) -
          (Fintype.card J : ℝ) * (2 * ∑ i, s i) := by
      simp only [f, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum]
    linarith
  by_cases hall : ∀ i, f i ≤ 0
  · exact sum_nonpos fun j _ => hall (a j)
  · push_neg at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hcard : 2 * ((univ.filter fun j => a j = i₀).card : ℝ) ≤ (Fintype.card J : ℝ) := by
      exact_mod_cast ha i₀
    calc
      (∑ j, f (a j)) ≤ ∑ j, ((if a j = i₀ then 2 * f i₀ else 0) - f i₀) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : a j = i₀
        · rw [if_pos hj, hj]
          linarith
        · rw [if_neg hj]
          have hpair := price_pair s hs (Ne.symm hj)
          dsimp only [f]
          linarith
      _ = ((univ.filter fun j => a j = i₀).card : ℝ) * (2 * f i₀) -
            (Fintype.card J : ℝ) * f i₀ := by
        rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ,
          nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hcard hi₀.le
        linarith

theorem one_matching {J E I : Type} [Fintype J] [Nonempty J] [Fintype I] [Fintype E]
    [DecidableEq E]
    (p : (E × Bool) ≃ (I × Fin 5)) (M : J → Finset E) (a : J → I → Fin 5)
    (hm : ∀ j i k, (p.symm (i,k)).1 ∈ M j ↔ k = a j i)
    (hf : ∀ e, 3 * (univ.filter fun j => e ∈ M j).card ≤ Fintype.card J)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (s : I → Fin 5 → ℝ) (hs : ∀ i k, 0 ≤ s i k) :
    ∃ j, 3 * ((∑ e ∈ M j, w e) + ∑ i, charge (price (s i) (a j i) false) (price (s i) (a j i) true)) ≤
      (∑ e, w e) + 2 * ∑ i, ∑ k, s i k := by
  have hcharges :
      (∑ j, 3 * ∑ i, charge (price (s i) (a j i) false) (price (s i) (a j i) true)) ≤
        (Fintype.card J : ℝ) * (2 * ∑ i, ∑ k, s i k) := by
    calc
      _ = ∑ i, 3 * ∑ j, charge (price (s i) (a j i) false) (price (s i) (a j i) true) := by
        simp_rw [mul_sum]
        exact sum_comm
      _ ≤ ∑ i, (Fintype.card J : ℝ) * (2 * ∑ k, s i k) := by
        refine sum_le_sum fun i _ => price_mean (s i) (hs i) (fun j => a j i) fun k => ?_
        have hfilt : (univ.filter fun j => a j i = k) =
            (univ.filter fun j => (p.symm (i,k)).1 ∈ M j) := by
          ext j
          simp [hm j i k, eq_comm]
        rw [hfilt]
        have := hf (p.symm (i,k)).1
        omega
      _ = (Fintype.card J : ℝ) * (2 * ∑ i, ∑ k, s i k) := by
        simp_rw [← mul_sum]
  have hweights : (∑ j, 3 * ∑ e ∈ M j, w e) ≤ (Fintype.card J : ℝ) * ∑ e, w e := by
    calc
      _ = ∑ j, ∑ e, if e ∈ M j then 3 * w e else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, sum_ite_mem, univ_inter]
      _ = ∑ e, ∑ j, if e ∈ M j then 3 * w e else 0 := sum_comm
      _ ≤ ∑ e, (Fintype.card J : ℝ) * w e := by
        refine sum_le_sum fun e _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hfe : 3 * ((univ.filter fun j => e ∈ M j).card : ℝ) ≤ (Fintype.card J : ℝ) := by
          exact_mod_cast hf e
        have := mul_le_mul_of_nonneg_right hfe (hw e)
        linarith
      _ = (Fintype.card J : ℝ) * ∑ e, w e := by
        rw [← mul_sum]
  have htot :
      (∑ j, 3 * ((∑ e ∈ M j, w e) +
          ∑ i, charge (price (s i) (a j i) false) (price (s i) (a j i) true))) ≤
        ∑ _j : J, ((∑ e, w e) + 2 * ∑ i, ∑ k, s i k) := by
    calc
      _ = (∑ j, 3 * ∑ e ∈ M j, w e) +
            ∑ j, 3 * ∑ i, charge (price (s i) (a j i) false) (price (s i) (a j i) true) := by
        simp_rw [mul_add, sum_add_distrib]
      _ ≤ (Fintype.card J : ℝ) * (∑ e, w e) +
            (Fintype.card J : ℝ) * (2 * ∑ i, ∑ k, s i k) := add_le_add hweights hcharges
      _ = ∑ _j : J, ((∑ e, w e) + 2 * ∑ i, ∑ k, s i k) := by
        rw [← mul_add, sum_const, card_univ, nsmul_eq_mul]
  by_contra h
  push_neg at h
  have hlt :
      (∑ _j : J, ((∑ e, w e) + 2 * ∑ i, ∑ k, s i k)) <
        ∑ j, 3 * ((∑ e ∈ M j, w e) +
          ∑ i, charge (price (s i) (a j i) false) (price (s i) (a j i) true)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
  exact not_lt_of_ge htot hlt

#print axioms price_mean
#print axioms one_matching

end CircuitSwitch
