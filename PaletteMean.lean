import JointFee

/-!
# Mean weight of color pairs

The sum of the pair weights is one fourth of the color count.
The sum of the weights of the pairs that contain one edge is one half.
-/

namespace RailBridge

open Finset

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K]

def palette (χ : E → K) (p : K × K) : Finset E :=
  univ.filter fun e => χ e = p.1 ∨ χ e = p.2

noncomputable def paletteWeight (p : K × K) : ℝ :=
  if p.1 = p.2 then 0 else 1 / (4 * ((Fintype.card K : ℝ) - 1))

theorem paletteWeight_pos (hk : 4 ≤ Fintype.card K) (p : K × K) (h : p.1 ≠ p.2) :
    0 < paletteWeight p := by
  have hk' : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  simp only [paletteWeight, if_neg h]
  exact div_pos one_pos (by linarith)

theorem paletteWeight_nonneg (hk : 4 ≤ Fintype.card K) (p : K × K) :
    0 ≤ paletteWeight p := by
  by_cases h : p.1 = p.2
  · simp [paletteWeight, h]
  · exact (paletteWeight_pos hk p h).le

private lemma paletteWeight_row {K : Type} [Fintype K] [DecidableEq K]
    (hk : 4 ≤ Fintype.card K) (a : K) :
    (∑ b : K, paletteWeight (a, b)) = 1 / 4 := by
  have hk' : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  rw [← add_sum_erase _ _ (mem_univ a)]
  simp only [paletteWeight, ↓reduceIte, zero_add]
  rw [sum_congr rfl fun b hb => if_neg (mem_erase.mp hb).1.symm]
  rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (Fintype.card K : ℝ) - 1 ≠ 0 := by linarith
  rw [mul_one_div, div_mul_eq_div_div_swap, div_self hne]

theorem palette_sum {K : Type} [Fintype K] [DecidableEq K]
    (hk : 4 ≤ Fintype.card K) :
    (∑ p : K × K, paletteWeight p) = (Fintype.card K : ℝ) / 4 := by
  rw [Fintype.sum_prod_type]
  simp [paletteWeight_row hk, div_eq_mul_inv]

theorem palette_incidence (χ : E → K) [∀ p, DecidablePred (· ∈ palette χ p)]
    (hk : 4 ≤ Fintype.card K) (e : E) :
    (∑ p : K × K, paletteWeight p * (if e ∈ palette χ p then 1 else 0)) = 1 / 2 := by
  rw [Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (χ e))]
  have h1 : (∑ b : K, paletteWeight (χ e, b) *
      (if e ∈ palette χ (χ e, b) then 1 else 0)) = 1 / 4 := by
    have hmem (b : K) : e ∈ palette χ (χ e, b) := by
      simp [palette]
    simp only [hmem, ↓reduceIte, mul_one]
    exact paletteWeight_row hk (χ e)
  have h2 : (∑ a ∈ univ.erase (χ e), ∑ b : K, paletteWeight (a, b) *
      (if e ∈ palette χ (a, b) then 1 else 0)) = 1 / 4 := by
    calc
      _ = ∑ a ∈ univ.erase (χ e), paletteWeight (χ e, a) := by
        refine sum_congr rfl fun a ha => ?_
        have hne : χ e ≠ a := (mem_erase.mp ha).1.symm
        rw [sum_eq_single (χ e)]
        · have hmem : e ∈ palette χ (a, χ e) := by simp [palette]
          simp [hmem, paletteWeight, eq_comm]
        · intro b _ hb
          have hnot : e ∉ palette χ (a, b) := by simp [palette, hne, hb.symm]
          simp [hnot]
        · intro h
          exact (h (mem_univ _)).elim
      _ = ∑ a : K, paletteWeight (χ e, a) := by
        rw [← add_sum_erase _ _ (mem_univ (χ e))]
        simp [paletteWeight]
      _ = 1 / 4 := paletteWeight_row hk (χ e)
  rw [h1, h2]
  norm_num

#print axioms paletteWeight_nonneg
#print axioms paletteWeight_pos
#print axioms palette_sum
#print axioms palette_incidence

end RailBridge
