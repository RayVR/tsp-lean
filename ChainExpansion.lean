import TerminalChains

/-!
Lower limit for the cut sum in `TerminalChains`.
The symmetric matrix `X` has nonnegative entries and row sums equal to `Q`.
The sum on `↥U × ↥B` gives `2 * Q ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, X u v`.
-/

namespace TerminalChains
open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

/-- If `U ⊆ A`, `B ⊆ Aᶜ`, `Fintype.card V ≤ 3 * B.card`, `0 < B.card`, and `96 * d + 16 ≤ U.card`,
the cut sum of `X` obeys `2 * Q ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, X u v`. -/
theorem cut_sum_ge_two_mul
    (d : ℕ) (A U B : Finset V)
    (hUA : U ⊆ A) (hBA : B ⊆ Aᶜ)
    (hV : Fintype.card V ≤ 3 * B.card) (hB : 0 < B.card) (hU : 96 * d + 16 ≤ U.card)
    (X : V → V → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hX_nonneg : ∀ u v : V, 0 ≤ X u v)
    (hX_symm : ∀ u v : V, X u v = X v u)
    (hX_row : ∀ u : V, ∑ v : V, X u v = Q)
    (E : ↥U × ↥B → ℝ)
    (hE_sum : ∑ j : ↥U × ↥B, E j ≤ 2 * ((4 * d * Fintype.card V : ℕ) : ℝ) * Q)
    (hstep : ∀ j : ↥U × ↥B, ∑ u ∈ A, X j.1.val u ≤ 2 * ∑ u ∈ A, X j.2.val u + 4 * E j) :
    2 * Q ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, X u v := by
  let L : ℝ := ∑ u ∈ A, ∑ v ∈ Aᶜ, X u v
  change 2 * Q ≤ L
  have hL_nonneg : 0 ≤ L :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hX_nonneg u v
  have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
  have hU_nonneg : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg U.card
  have hsum_step :
      ∑ j : ↥U × ↥B, ∑ u ∈ A, X j.1.val u ≤
        ∑ j : ↥U × ↥B, (2 * ∑ u ∈ A, X j.2.val u + 4 * E j) :=
    Finset.sum_le_sum fun j _ => hstep j
  have hlhs_eq :
      ∑ j : ↥U × ↥B, ∑ u ∈ A, X j.1.val u =
        (B.card : ℝ) * ∑ x ∈ U, ∑ u ∈ A, X x u := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_coe_sort U (fun x => ∑ u ∈ A, X x u)]
  have hrow_split : ∀ x : V, ∑ u ∈ A, X x u = Q - ∑ v ∈ Aᶜ, X x v := by
    intro x
    have h := Finset.sum_add_sum_compl A (fun v => X x v)
    rw [hX_row x] at h
    linarith
  have hU_sub : ∑ x ∈ U, ∑ v ∈ Aᶜ, X x v ≤ L :=
    Finset.sum_le_sum_of_subset_of_nonneg hUA fun x _ _ =>
      Finset.sum_nonneg fun v _ => hX_nonneg x v
  have hU_lb : (U.card : ℝ) * Q - L ≤ ∑ x ∈ U, ∑ u ∈ A, X x u := by
    have heq : ∑ x ∈ U, ∑ u ∈ A, X x u = (U.card : ℝ) * Q - ∑ x ∈ U, ∑ v ∈ Aᶜ, X x v := by
      calc
        ∑ x ∈ U, ∑ u ∈ A, X x u
            = ∑ x ∈ U, (Q - ∑ v ∈ Aᶜ, X x v) :=
              Finset.sum_congr rfl fun x _ => hrow_split x
        _ = ∑ x ∈ U, Q - ∑ x ∈ U, ∑ v ∈ Aᶜ, X x v := Finset.sum_sub_distrib
        _ = (U.card : ℝ) * Q - ∑ x ∈ U, ∑ v ∈ Aᶜ, X x v := by
              simp [nsmul_eq_mul]
    linarith
  have hlhs_lb :
      (B.card : ℝ) * ((U.card : ℝ) * Q - L) ≤ ∑ j : ↥U × ↥B, ∑ u ∈ A, X j.1.val u := by
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hU_lb hB_nonneg
  have hrhs_split :
      ∑ j : ↥U × ↥B, (2 * ∑ u ∈ A, X j.2.val u + 4 * E j) =
        2 * (∑ j : ↥U × ↥B, ∑ u ∈ A, X j.2.val u) + 4 * ∑ j : ↥U × ↥B, E j := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsecond_eq :
      ∑ j : ↥U × ↥B, ∑ u ∈ A, X j.2.val u =
        (U.card : ℝ) * ∑ y ∈ B, ∑ u ∈ A, X y u := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [Finset.sum_coe_sort B (fun y => ∑ u ∈ A, X y u)]
  have hB_ub : ∑ y ∈ B, ∑ u ∈ A, X y u ≤ L := by
    calc
      ∑ y ∈ B, ∑ u ∈ A, X y u
          ≤ ∑ y ∈ Aᶜ, ∑ u ∈ A, X y u :=
            Finset.sum_le_sum_of_subset_of_nonneg hBA fun y _ _ =>
              Finset.sum_nonneg fun u _ => hX_nonneg y u
      _ = ∑ u ∈ A, ∑ y ∈ Aᶜ, X y u := Finset.sum_comm
      _ = ∑ u ∈ A, ∑ y ∈ Aᶜ, X u y := by
            refine Finset.sum_congr rfl fun u _ => ?_
            exact Finset.sum_congr rfl fun y _ => hX_symm y u
      _ = L := rfl
  have hrhs_ub :
      ∑ j : ↥U × ↥B, (2 * ∑ u ∈ A, X j.2.val u + 4 * E j) ≤
        2 * (U.card : ℝ) * L + 4 * ∑ j : ↥U × ↥B, E j := by
    rw [hrhs_split, hsecond_eq]
    have hmul : (U.card : ℝ) * ∑ y ∈ B, ∑ u ∈ A, X y u ≤ (U.card : ℝ) * L :=
      mul_le_mul_of_nonneg_left hB_ub hU_nonneg
    linarith
  have hprod_ineq :
      (B.card : ℝ) * ((U.card : ℝ) * Q - L) ≤
        2 * (U.card : ℝ) * L + 4 * ∑ j : ↥U × ↥B, E j :=
    le_trans hlhs_lb (le_trans hsum_step hrhs_ub)
  have hV_cast : (Fintype.card V : ℝ) ≤ 3 * (B.card : ℝ) := by
    exact_mod_cast hV
  have herr : 4 * ∑ j : ↥U × ↥B, E j ≤ 96 * (d : ℝ) * (B.card : ℝ) * Q := by
    have h1 : 4 * ∑ j : ↥U × ↥B, E j ≤ 4 * (2 * ((4 * d * Fintype.card V : ℕ) : ℝ) * Q) := by
      linarith
    have hcast : ((4 * d * Fintype.card V : ℕ) : ℝ) = 4 * (d : ℝ) * (Fintype.card V : ℝ) := by
      push_cast
      ring
    have hdQ : 0 ≤ 32 * (d : ℝ) * Q :=
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d)) hQ
    have h2 : 32 * (d : ℝ) * Q * (Fintype.card V : ℝ) ≤ 32 * (d : ℝ) * Q * (3 * (B.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hV_cast hdQ
    rw [hcast] at h1
    linarith
  have hcomb :
      (B.card : ℝ) * ((U.card : ℝ) * Q - L) ≤
        2 * (U.card : ℝ) * L + 96 * (d : ℝ) * (B.card : ℝ) * Q := by
    linarith
  have hU_le_3B : (U.card : ℝ) ≤ 3 * (B.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_univ U) hV
  have hU_ge : 96 * (d : ℝ) + 16 ≤ (U.card : ℝ) := by
    exact_mod_cast hU
  have hBQ_nonneg : 0 ≤ (B.card : ℝ) * Q := mul_nonneg hB_nonneg hQ
  have h16 : 16 * ((B.card : ℝ) * Q) ≤ ((U.card : ℝ) - 96 * (d : ℝ)) * ((B.card : ℝ) * Q) :=
    mul_le_mul_of_nonneg_right (by linarith) hBQ_nonneg
  have h7 : (2 * (U.card : ℝ) + (B.card : ℝ)) * L ≤ (7 * (B.card : ℝ)) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL_nonneg
  have h14 : (7 * (B.card : ℝ)) * (2 * Q) ≤ (7 * (B.card : ℝ)) * L := by
    linarith
  have h7B_pos : (0 : ℝ) < 7 * (B.card : ℝ) := by
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
    linarith
  exact le_of_mul_le_mul_left h14 h7B_pos

#print axioms cut_sum_ge_two_mul

end TerminalChains
