import SquareParityMix
import SquareTreeHull
import FactorOptimum

/-!
# Square weights for a regular quotient

A regular quotient gives a mixture of switch tours at the uniform tree marginal.
The second connection uses the same constant weight on each square.
The parity correction uses weight `1 / k` on each square.
Each cut of the quotient has a minimum of `k` squares, and this gives the two cut bounds.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- The weight interval has width `3/8 - (3 - 2 / Fintype.card F) / (4 * k)`. -/
theorem square_tree_mix (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    (a : I → ℝ)
    (ha : ∀ i, (5 - 4 / (Fintype.card F : ℝ)) / (4 * (k : ℝ)) ≤ a i)
    (hu : ∀ i, a i ≤ 3/8 + (2 - 2 / (Fintype.card F : ℝ)) / (4 * (k : ℝ)))
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nonempty F := ⟨pi r⟩
  let d : ℝ := 2 / (Fintype.card F : ℝ)
  let p : ℝ := (2 - d) / k
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hF : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hd : 0 ≤ d := by positivity
  have hd2 : d ≤ 2 := div_le_self (by norm_num) hF
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hcut_mul (x : ℝ) (hx : 0 ≤ x) (g : F → Bool) (hg : ∃ i j, g i ≠ g j) :
      (k : ℝ) * x ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then x else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcut g hg)) hx
  refine square_parity_mix hs hM hH hL hMi hHi he hc hcomm hv hw a (fun _ => p) (fun _ => p)
    (fun _ => 1 / (k : ℝ)) (fun _ => hp) (fun _ => div_le_one_of_le₀ (by linarith) (by linarith))
    (fun _ => by positivity) (fun _ => one_div_le_one_div_of_le (by norm_num) (by linarith))
    (fun i => by
      linarith [ha i, show (5 - 4 / (Fintype.card F : ℝ)) / (4 * (k : ℝ)) =
        (2 * p + 1 / k) / 4 by dsimp only [p, d]; ring])
    (fun i => by
      linarith [hu i, show (2 - 2 / (Fintype.card F : ℝ)) / (4 * (k : ℝ)) =
        p / 4 by dsimp only [p, d]; ring])
    (fun _ => 0) (fun _ => le_rfl) d hd
    (by simp [d, div_mul_cancel₀ 2 (by linarith : (Fintype.card F : ℝ) ≠ 0)])
    (fun g hg => by simpa [p, mul_div_cancel₀ _ hk0] using hcut_mul p hp g hg)
    (fun g hg => by simpa [mul_inv_cancel₀ hk0] using hcut_mul (1 / k) (by positivity) g hg)
    hn r c cs cz ct ?_
  obtain ⟨_, ⟨_, _, l, hl, hcost⟩, hle⟩ := minimum_of_mixture
    (square_tree_hull hs hM hH hL hMi hHi hc hv hw k hk hcut hsize hn r) c
  exact ⟨l, hl, (hcost c cs).symm.trans_le hle⟩

#print axioms square_tree_mix

end FundamentalMatch
