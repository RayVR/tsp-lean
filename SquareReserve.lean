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

/-- One unit of extra capacity can cover deficits on several cuts.
A uniform discount can use part of the same budget. -/
theorem square_discount_tour (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 3/8)
    (u : I → ℝ) (hp : ∀ i, 0 ≤ u i) (d : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hbudget : d * Fintype.card F + 2 * ∑ i, u i ≤ 2)
    (hlocal : ∀ i, 3 * u i ≤ 4 * a i * (2 - d))
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      5 - d ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
        then 4 * a i + u i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nonempty F := ⟨pi r⟩
  let t := 3 / (5 - d)
  have h5 : 0 < 5 - d := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_iff₀ h5).mpr (by linarith))
  have hprod : t * (5 - d) = 3 := div_mul_cancel₀ _ h5.ne'
  let z (i) := 4 * a i - t * (4 * a i + u i)
  have hz (i) : 0 ≤ z i := by
    apply sub_nonneg.mpr
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ h5]
    linarith [hlocal i]
  have ha' (i) : z i ≤ 4 * a i :=
    sub_le_self _ (mul_nonneg ht (add_nonneg (mul_nonneg (by norm_num) (ha i)) (hp i)))
  refine square_split_bound hs hM hH hL hMi hHi he hc hcomm hv hw a z hz ha' hu
    ?_ ?_ hn r c cs cz ct
  · intro p hpos
    obtain ⟨T,hT,hcT⟩ := RailBridge.discounted_connection (squareEnds v pi) ∅ z hz u hp
      d hd hbudget (by
        intro g hg _
        have heq (i) : z i + u i = (1 - t) * (4 * a i + u i) := by unfold z; ring
        have h := hcut g hg
        rw [← sum_filter] at h ⊢
        simp_rw [heq,← mul_sum]
        exact le_trans (by linarith only [hprod]) (mul_le_mul_of_nonneg_left h h1)) p hpos
    exact ⟨T,by simpa using hT,hcT⟩
  intro g hg
  have h := hcut g hg
  rw [← sum_filter] at h ⊢
  simp_rw [z,sub_sub_cancel,← mul_sum]
  exact hprod.symm.le.trans (mul_le_mul_of_nonneg_left h ht)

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
  have hF : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
  let d := 2 / (Fintype.card F : ℝ)
  have hd : d ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine square_discount_tour hs hM hH hL hMi hHi he hc hcomm hv hw a ha hu
    (fun _ => 0) (fun _ => le_rfl) d (by unfold d; positivity) hd ?_ ?_ ?_ hn r c cs cz ct
  · have he : d * Fintype.card F = 2 := div_mul_cancel₀ _ (by linarith)
    simp [he]
  · intro i
    rw [mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (ha i)) (sub_nonneg.mpr hd)
  intro g hg
  have h := hcut g hg
  rw [← sum_filter] at h ⊢
  simp_rw [add_zero,← mul_sum]
  unfold d
  linarith

#print axioms square_discount_tour
#print axioms square_reserve_four_thirds

end FundamentalMatch
