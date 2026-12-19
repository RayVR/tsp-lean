import SquareParityMix
import SquareTreeHull
import FactorOptimum

/-!
# Independent light weights for a regular quotient

A tour mixture with the uniform tree marginal allows more weight
on individual squares than the price estimate for positive switches.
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

/-- The interval has width `3/4 * (1/2 - 1/k)`. -/
theorem square_tree_mix (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    (a : I → ℝ)
    (ha : ∀ i, (5 - 2 / (Fintype.card F : ℝ)) / (4 * (k : ℝ)) ≤ a i)
    (hu : ∀ i, a i ≤ 3/8 + (2 - 2 / (Fintype.card F : ℝ)) / (4 * (k : ℝ)))
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  let p := (2 - 2 / (Fintype.card F : ℝ)) / k
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlo (i : I) : 3 / (k : ℝ) ≤ 4 * a i - p := by
    apply le_sub_iff_add_le.mpr
    calc
      _ = 4 * ((5 - 2 / (Fintype.card F : ℝ)) / (4 * (k : ℝ))) := by
        unfold p
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha i) (by norm_num)
  refine square_parity_mix hs hM hH hL hMi hHi he hc hcomm hv hw a (fun _ => p)
    (fun i => by linarith [hlo i,show (0 : ℝ) < 3 / k by positivity])
    (fun i => ?_) ?_ hn r c cs cz ct ?_
  · have h : a i ≤ 3/8 + p / 4 := by
      apply (hu i).trans_eq
      unfold p
      ring
    linarith
  · intro g hg
    let D := univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
    rw [← sum_filter]
    calc
      (3 : ℝ) = k * (3 / (k : ℝ)) := (mul_div_cancel₀ _ hk'.ne').symm
      _ ≤ (D.card : ℝ) * (3 / k) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcut g hg)) (by positivity)
      _ = ∑ _i ∈ D, (3 : ℝ) / k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => hlo i
  obtain ⟨_,⟨_,_,l,hl,hcost⟩,hle⟩ := minimum_of_mixture
    (square_tree_hull hs hM hH hL hMi hHi hc hv hw k hk hcut hsize hn r) c
  exact ⟨l,hl,(hcost c cs).symm.trans_le hle⟩

#print axioms square_tree_mix

end FundamentalMatch
