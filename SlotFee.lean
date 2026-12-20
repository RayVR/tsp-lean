import MidpointCost

/-!
# Slot fee sum

The proof uses `turnFee_mean` and a bound on the midpoint distance sum.
-/

namespace FundamentalMatch
open Finset

private lemma cost_nonneg {W : Type} (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) (x y : W) : 0 ≤ c x y := by
  linarith [cz x, cs x y, ct x y x]

private lemma sum_offdiag_add {K : Type} [Fintype K] [DecidableEq K] (f : K → ℝ) :
    (∑ a : K, ∑ b : K, if a = b then 0 else f a + f b) =
      2 * ((Fintype.card K : ℝ) - 1) * ∑ a : K, f a := by
  have hrow : ∀ a : K, (∑ b : K, if a = b then 0 else f a + f b) =
      ((Fintype.card K : ℝ) - 2) * f a + ∑ b : K, f b := by
    intro a
    have hdiag : (∑ b : K, if a = b then f a + f b else 0) = f a + f a := by
      simp
    have hsplit : (∑ b : K, (f a + f b)) =
        (∑ b : K, if a = b then 0 else f a + f b) + (f a + f a) := by
      rw [← hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsplit
    linarith
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

private lemma slot_fee_poly {k L H : ℝ} (hk : 4 ≤ k) (hL : 0 ≤ L) (hH : 0 ≤ H) :
    k ^ 2 * (L + H) / 4 - 3 / 2 * (k - 1) * H ≤
      k * (k - 1) * (L / 3 + (1 / 3 - 4 / (3 * k)) * H) := by
  have hk0 : k ≠ 0 := by linarith
  have hgap :
      k * (k - 1) * (L / 3 + (1 / 3 - 4 / (3 * k)) * H) -
        (k ^ 2 * (L + H) / 4 - 3 / 2 * (k - 1) * H) =
      (k * (k - 4) * L + (k ^ 2 - 2 * k - 2) * H) / 12 := by
    field_simp [hk0]
    ring
  have hk_nonneg : 0 ≤ k := by linarith
  have hk4 : 0 ≤ k - 4 := by linarith
  have hq : 0 ≤ k ^ 2 - 2 * k - 2 := by nlinarith
  have h1 : 0 ≤ k * (k - 4) * L := mul_nonneg (mul_nonneg hk_nonneg hk4) hL
  have h2 : 0 ≤ (k ^ 2 - 2 * k - 2) * H := mul_nonneg hq hH
  linarith

/-- The sum of turn fees on pairs of different slots has an upper bound from the matching cost and the slot cost. -/
theorem slot_fee_sum {K W : Type} [Fintype K] [DecidableEq K]
    (hk : 4 ≤ Fintype.card K) (w : K → Bool → W) (M : W → W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z)
    (hmean : 4 * (∑ a, ∑ b, middleDist w c a b) ≤
      (Fintype.card K : ℝ)^2 *
        ((∑ x : K × Bool, c (w x.1 x.2) (M (w x.1 x.2))) / 2 +
         ∑ a, c (w a false) (w a true))) :
    (∑ a : K, ∑ b : K, if a = b then 0 else (∑ i, ∑ j, turnFee w c a b i j) / 4) ≤
      (Fintype.card K : ℝ) * (Fintype.card K - 1 : ℝ) *
        (((∑ x : K × Bool, c (w x.1 x.2) (M (w x.1 x.2))) / 2) / 3 +
         (1 / 3 - 4 / (3 * (Fintype.card K : ℝ))) * ∑ a, c (w a false) (w a true)) := by
  set k : ℝ := (Fintype.card K : ℝ)
  set H : ℝ := ∑ a : K, c (w a false) (w a true)
  set L : ℝ := (∑ x : K × Bool, c (w x.1 x.2) (M (w x.1 x.2))) / 2
  have hpair : ∀ a b : K,
      (if a = b then (0 : ℝ) else (∑ i, ∑ j, turnFee w c a b i j) / 4) ≤
        middleDist w c a b -
          (if a = b then (0 : ℝ) else 3 / 2 * (halfLink w c a + halfLink w c b)) := by
    intro a b
    by_cases hab : a = b
    · simp [hab, middle_zero]
    · simp only [if_neg hab]
      linarith [turnFee_mean w c cs ct a b hab]
  have hsum :
      (∑ a : K, ∑ b : K, if a = b then (0 : ℝ) else (∑ i, ∑ j, turnFee w c a b i j) / 4) ≤
        (∑ a : K, ∑ b : K, middleDist w c a b) -
          (∑ a : K, ∑ b : K,
            if a = b then (0 : ℝ) else 3 / 2 * (halfLink w c a + halfLink w c b)) := by
    calc (∑ a : K, ∑ b : K, if a = b then (0 : ℝ) else (∑ i, ∑ j, turnFee w c a b i j) / 4)
        ≤ ∑ a : K, ∑ b : K,
            (middleDist w c a b -
              if a = b then (0 : ℝ) else 3 / 2 * (halfLink w c a + halfLink w c b)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hhalf : (∑ a : K, halfLink w c a) = H / 2 := by
    simp [H, halfLink, Finset.sum_div]
  have hsub :
      (∑ a : K, ∑ b : K,
        if a = b then (0 : ℝ) else 3 / 2 * (halfLink w c a + halfLink w c b)) =
      3 / 2 * (k - 1) * H := by
    have hfactor :
        (∑ a : K, ∑ b : K,
          if a = b then (0 : ℝ) else 3 / 2 * (halfLink w c a + halfLink w c b)) =
        3 / 2 * (∑ a : K, ∑ b : K,
          if a = b then (0 : ℝ) else halfLink w c a + halfLink w c b) := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [hfactor, sum_offdiag_add, hhalf]
    ring
  have hk_real : (4 : ℝ) ≤ k := by
    dsimp [k]
    exact_mod_cast hk
  have hH : 0 ≤ H := Finset.sum_nonneg fun a _ => cost_nonneg c cs cz ct _ _
  have hL : 0 ≤ L := div_nonneg (Finset.sum_nonneg fun x _ => cost_nonneg c cs cz ct _ _) (by norm_num)
  have hmid : (∑ a : K, ∑ b : K, middleDist w c a b) ≤ k ^ 2 * (L + H) / 4 := by
    linarith
  have hpoly := slot_fee_poly hk_real hL hH
  linarith

#print axioms slot_fee_sum

end FundamentalMatch
