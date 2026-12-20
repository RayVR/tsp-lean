import SlotAverage

/-!
# Mean local price for slot pairs

Each slot has the same count of items at each index.
Equal slots have price zero. The mean price for all pairs is a multiple of the mean for distinct slots.
This result gives an upper bound on the mean local price.
-/

namespace RailBridge

open Finset

theorem mean_local_prices {F J K : Type} [Fintype F] [Fintype J] [Nonempty J]
    [Fintype K] [DecidableEq K] (hk : 4 ≤ Fintype.card K) (a : J → F → K)
    (hf : ∀ z k, Fintype.card K * (univ.filter fun j => a j z = k).card = Fintype.card J)
    (Q : F → K → K → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hQ : (∑ i, ∑ j, if i = j then 0 else ∑ z, Q z i j) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * u) :
    (∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) *
      ∑ z, if a x.1 z = a x.2 z then 0 else Q z (a x.1 z) (a x.2 z)) ≤ u := by
  set k : ℝ := (Fintype.card K : ℝ)
  set m : ℝ := (Fintype.card J : ℝ)
  have hk' : (4 : ℝ) ≤ k := show (4 : ℝ) ≤ Fintype.card K by exact_mod_cast hk
  have hk_pos : 0 < k := by linarith
  have hm_pos : 0 < m := show (0 : ℝ) < Fintype.card J by exact_mod_cast Fintype.card_pos (α := J)
  let g : F → K → K → ℝ := fun z i j => if i = j then 0 else Q z i j
  let L : ℝ := ∑ x : J × J, (1 / (Fintype.card (J × J) : ℝ)) * ∑ z, g z (a x.1 z) (a x.2 z)
  have hL : k ^ 2 * L = ∑ i, ∑ j, if i = j then 0 else ∑ z, Q z i j := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm_pos.ne')
    have hmL : m ^ 2 * L = ∑ x : J × J, ∑ z, g z (a x.1 z) (a x.2 z) := by
      dsimp only [L]
      rw [← mul_sum, Fintype.card_prod, Nat.cast_mul, ← sq, ← mul_assoc,
        mul_one_div_cancel (pow_ne_zero 2 hm_pos.ne'), one_mul]
    calc
      m ^ 2 * (k ^ 2 * L) = k ^ 2 * (m ^ 2 * L) := by ring
      _ = k ^ 2 * ∑ z, ∑ x : J × J, g z (a x.1 z) (a x.2 z) := by rw [hmL, sum_comm]
      _ = ∑ z, k ^ 2 * ∑ x : J × J, g z (a x.1 z) (a x.2 z) := by rw [mul_sum]
      _ = ∑ z, m ^ 2 * ∑ i, ∑ j, g z i j := by
        refine sum_congr rfl fun z _ => ?_
        exact slot_average (fun j => a j z) (hf z) (g z)
      _ = m ^ 2 * ∑ z, ∑ i, ∑ j, g z i j := by rw [← mul_sum]
      _ = m ^ 2 * ∑ i, ∑ j, ∑ z, g z i j := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_comm
      _ = m ^ 2 * ∑ i, ∑ j, if i = j then 0 else ∑ z, Q z i j := by
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        dsimp only [g]
        split_ifs <;> simp
  have hle : k ^ 2 * L ≤ k ^ 2 * u := by nlinarith
  exact le_of_mul_le_mul_left hle (pow_pos hk_pos 2)

#print axioms mean_local_prices

end RailBridge
