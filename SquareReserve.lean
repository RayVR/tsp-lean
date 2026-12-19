import SquareParityMix

/-!
# Four thirds from the light weight of each cut

Each square may have a different weight from zero to three eighths.
Write `n` for the number of circles.
The minimum sum of light weights on each cut of circles is `(5 - 2/n)/4`.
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

/-- Use the same fraction of each light weight for the tree. -/
theorem square_reserve_four_thirds (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 3/8)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      (5 - 2 / (Fintype.card F : ℝ)) / 4 ≤
        ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then a i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nonempty F := ⟨pi r⟩
  let d := 2 - 2 / (Fintype.card F : ℝ)
  have hd : 0 ≤ d := by
    have hF : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  let t := 4 * d / (d + 3)
  have hpos : 0 < d + 3 := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have h4 : t ≤ 4 := (div_le_iff₀ hpos).mpr (by linarith)
  have htd : t * (d + 3) = 4 * d := div_mul_cancel₀ _ hpos.ne'
  have heq : 5 - 2 / (Fintype.card F : ℝ) = d + 3 := by unfold d; ring
  refine square_split_bound hs hM hH hL hMi hHi he hc hcomm hv hw a (fun i => t * a i)
    (fun i => mul_nonneg ht (ha i)) (fun i => mul_le_mul_of_nonneg_right h4 (ha i)) hu ?_ ?_ hn r c cs cz ct
  · intro g hg
    have h := hcut g hg
    rw [← sum_filter] at h ⊢
    rw [← mul_sum]
    change d ≤ _
    rw [heq] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h ht)
    rw [← mul_div_assoc, htd]
    exact le_of_eq (by ring)
  · intro g hg
    have h := hcut g hg
    rw [← sum_filter] at h ⊢
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    rw [heq] at h
    rw [← sub_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h4))
    rw [← mul_div_assoc, sub_mul, htd]
    exact le_of_eq (by ring)

#print axioms square_reserve_four_thirds

end FundamentalMatch
