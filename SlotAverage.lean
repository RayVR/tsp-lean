import PaletteMean

/-!
# Mean for slots with equal frequencies

Each slot has the same count of items.
A sum for all pairs of items gives the mean for all pairs of slots.
This result gives an upper bound on the mean cost of slot pairs.
-/

namespace RailBridge

open Finset

private lemma slot_average_one {J K : Type} [Fintype J] [Fintype K] [DecidableEq K]
    (a : J → K) (hf : ∀ k, Fintype.card K * (univ.filter fun j => a j = k).card = Fintype.card J)
    (f : K → ℝ) :
    (Fintype.card K : ℝ) * (∑ j : J, f (a j)) = (Fintype.card J : ℝ) * ∑ k : K, f k := by
  rw [← Finset.sum_fiberwise univ a (fun j => f (a j)), mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hfib : (∑ j ∈ univ.filter fun j => a j = k, f (a j)) =
      ((univ.filter fun j => a j = k).card : ℝ) * f k := by
    rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2], sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card K : ℝ) * ((univ.filter fun j => a j = k).card : ℝ) =
      (Fintype.card J : ℝ) := by
    exact_mod_cast hf k
  rw [hfib, ← mul_assoc, hcard]

theorem slot_average {J K : Type} [Fintype J] [Fintype K] [DecidableEq K]
    (a : J → K) (hf : ∀ k, Fintype.card K * (univ.filter fun j => a j = k).card = Fintype.card J)
    (g : K → K → ℝ) :
    (Fintype.card K : ℝ)^2 * (∑ x : J × J, g (a x.1) (a x.2)) =
      (Fintype.card J : ℝ)^2 * ∑ i, ∑ j, g i j := by
  rw [Fintype.sum_prod_type]
  calc
    (Fintype.card K : ℝ)^2 * ∑ x₁ : J, ∑ x₂ : J, g (a x₁) (a x₂)
        = (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) * ∑ x₁ : J, ∑ x₂ : J, g (a x₁) (a x₂)) := by
          ring
    _ = (Fintype.card K : ℝ) * ((Fintype.card J : ℝ) * ∑ i : K, ∑ x₂ : J, g i (a x₂)) := by
          rw [slot_average_one a hf fun i => ∑ x₂ : J, g i (a x₂)]
    _ = (Fintype.card J : ℝ) * ∑ i : K, ((Fintype.card K : ℝ) * ∑ x₂ : J, g i (a x₂)) := by
          rw [mul_left_comm, mul_sum]
    _ = (Fintype.card J : ℝ) * ∑ i : K, ((Fintype.card J : ℝ) * ∑ j : K, g i j) := by
          simp_rw [slot_average_one a hf]
    _ = (Fintype.card J : ℝ)^2 * ∑ i : K, ∑ j : K, g i j := by
          rw [← mul_sum, ← mul_assoc, sq]

theorem slot_incidence {J K : Type} [Fintype J] [Nonempty J] [Fintype K] [DecidableEq K]
    (a : J → K) (hf : ∀ k, Fintype.card K * (univ.filter fun j => a j = k).card = Fintype.card J)
    (hk : 4 ≤ Fintype.card K) (t : K) (W : ℝ) (hW : 0 < W)
    (hw : let k := (Fintype.card K : ℝ)
          6 * (k - 1) * (k - 2) ≤ (k - 3) * W) :
    let k := (Fintype.card K : ℝ)
    (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
      (if a x.1 = a x.2 then 1 / k else if t = a x.1 ∨ t = a x.2 then 0 else 1 / W)) ≤
      (k + 3) / (6 * k^2) := by
  intro k
  have hk' : (4 : ℝ) ≤ k := show (4 : ℝ) ≤ Fintype.card K by exact_mod_cast hk
  have hk_pos : 0 < k := by linarith
  have hJ_pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  let g : K → K → ℝ := fun i j =>
    if i = j then 1 / k else if t = i ∨ t = j then 0 else 1 / W
  have havg : (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) * g (a x.1) (a x.2)) =
      (1 / k^2) * ∑ i, ∑ j, g i j := by
    rw [← mul_sum, Fintype.card_prod, Nat.cast_mul, ← sq, one_div_mul_eq_div, one_div_mul_eq_div,
      div_eq_div_iff (pow_ne_zero 2 hJ_pos.ne') (pow_ne_zero 2 hk_pos.ne')]
    have h := slot_average a hf g
    change k ^ 2 * ∑ x : J × J, g (a x.1) (a x.2) = _ at h
    linarith
  have hsum : (∑ i : K, ∑ j : K, g i j) = 1 + (k - 1) * (k - 2) / W := by
    rw [← add_sum_erase _ _ (mem_univ t)]
    have hrow_t : (∑ j : K, g t j) = 1 / k := by
      rw [sum_eq_single t]
      · simp [g]
      · intro j _ hjt
        simp [g, hjt.symm]
      · intro h
        exact (h (mem_univ t)).elim
    have hrow : ∀ i ∈ univ.erase t, (∑ j : K, g i j) = 1 / k + (k - 2) / W := by
      intro i hi
      have hit : i ≠ t := (mem_erase.mp hi).1
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hit.symm, mem_univ t⟩)]
      have hgii : g i i = 1 / k := by simp [g]
      have hgit : g i t = 0 := by simp [g, hit]
      rw [hgii, hgit, zero_add]
      rw [sum_congr rfl fun j hj => show g i j = 1 / W by
        have hjt : j ≠ t := (mem_erase.mp hj).1
        have hji : j ≠ i := (mem_erase.mp (mem_erase.mp hj).2).1
        simp [g, hji.symm, hit.symm, hjt.symm]]
      rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hit.symm, mem_univ t⟩),
        card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, mul_one_div]
      change 1 / k + (k - 1 - 1) / W = 1 / k + (k - 2) / W
      ring
    rw [hrow_t, sum_congr rfl hrow, sum_const, card_erase_of_mem (mem_univ t), card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    change 1 / k + (k - 1) * (1 / k + (k - 2) / W) = 1 + (k - 1) * (k - 2) / W
    have hkk : k * (1 / k) = 1 := mul_one_div_cancel hk_pos.ne'
    linarith [show 1 / k + (k - 1) * (1 / k + (k - 2) / W) =
      k * (1 / k) + (k - 1) * (k - 2) / W by ring]
  change (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) * g (a x.1) (a x.2)) ≤
    (k + 3) / (6 * k^2)
  rw [havg, hsum]
  have h1 : (k - 1) * (k - 2) / W ≤ (k - 3) / 6 := by
    rw [div_le_div_iff₀ hW (by norm_num)]
    linarith
  have h2 : 1 + (k - 1) * (k - 2) / W ≤ (k + 3) / 6 := by linarith
  calc
    (1 / k^2) * (1 + (k - 1) * (k - 2) / W)
        ≤ (1 / k^2) * ((k + 3) / 6) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (sq_nonneg k))
    _ = (k + 3) / (6 * k^2) := by ring

#print axioms slot_average
#print axioms slot_incidence

end RailBridge
