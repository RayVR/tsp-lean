import HexagonPrices

/-!
# A bound for a square from two edge statistics

The matching frequency controls the unit edge price. The mean walk
count controls the light price. No bound on the cost of a repair
conditional on a particular matching is necessary.
-/

namespace CubicShores
open Finset Hexagon

noncomputable section

def charge (U H L : ℝ) (n : ℕ) :=
  U + (if n ≠ 1 then U else 0) + squarePrice H L n

def allowance (U H L a : ℝ) :=
  4 / 3 * (U + ((1 - a) * H + a * L)) - min H L / 6

private theorem charge_le (U H L : ℝ) {n : ℕ} (hn : n ≤ 2) :
    charge U H L n ≤ U + 3/4 * H + min H L / 2 + (if n ≠ 1 then U - H/4 else 0) +
      (n : ℝ) * max (L - H) 0 / 2 := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases le_total H L with hle|hle
  · rcases h with rfl|rfl|rfl <;>
      simp [charge,squarePrice,min_eq_left hle,min_eq_right (sub_nonneg.mpr hle),
        max_eq_left (sub_nonneg.mpr hle)] <;> linarith
  rcases h with rfl|rfl|rfl <;>
    simp [charge,squarePrice,min_eq_right hle,min_eq_left (sub_nonpos.mpr hle),
      max_eq_right (sub_nonpos.mpr hle)] <;> linarith

theorem total_charge {J : Type} [Fintype J] (m : J → ℕ) (U H L a : ℝ)
    (hm : ∀ j, m j ≤ 2) (hf : 3 * (univ.filter fun j => m j ≠ 1).card = Fintype.card J)
    (hb : 3 * (∑ j, (m j : ℝ)) ≤ 8 * a * Fintype.card J) (hu : a ≤ 1/2) :
    (∑ j, charge U H L (m j)) ≤ Fintype.card J * allowance U H L a := by
  refine (sum_le_sum (fun j _ => charge_le U H L (hm j))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul,← sum_div,← sum_mul]
  have hfr : 3 * ((univ.filter fun j => m j ≠ 1).card : ℝ) = Fintype.card J := by
    exact_mod_cast hf
  rw [show ((univ.filter fun j => m j ≠ 1).card : ℝ) = Fintype.card J / 3 by linarith]
  unfold allowance
  rcases le_total H L with hle|hle
  · rw [min_eq_left hle,max_eq_left (sub_nonneg.mpr hle)]
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hle)]
  rw [min_eq_right hle,max_eq_right (sub_nonpos.mpr hle)]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hle))]

end

end CubicShores
