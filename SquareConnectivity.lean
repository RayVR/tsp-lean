import UnequalSquares
import SquareReserve

/-!
# Independent square weights from the cut size of the quotient

For a quotient with edge connectivity k, each square can have its own light weight
from `2(k−1)/k²` to one half. The same rounding applies to all costs.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw

theorem square_cut_four_thirds (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (a : I → ℝ) (ha : ∀ i, 2 * ((k : ℝ)-1) / (k : ℝ)^2 ≤ a i) (hu : ∀ i, a i ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    let x := squareTable v M H L a
    SubtourFeasible x ∧ x ∈ convexHull ℝ (roundings M H L) ∧
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x := by
  have hk' : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hp : (0 : ℝ) < k := by linarith
  have hlo (i : I) : 1 / (k : ℝ) ≤ a i := by
    apply le_trans _ (ha i)
    rw [le_div_iff₀ (pow_pos hp 2),sq,← mul_assoc,div_mul_cancel₀ _ hp.ne',one_mul]
    linarith
  have hx : SubtourFeasible (squareTable v M H L a) := by
    rw [square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw a
      (fun i => le_trans (by positivity) (hlo i)) hu]
    intro g hg
    let S := univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
    have hS : (k : ℝ) ≤ S.card := Nat.cast_le.mpr (hcut g hg)
    rw [← sum_filter]
    calc
      (2 : ℝ) ≤ (S.card : ℝ) * (2 * (1 / (k : ℝ))) := by
        rw [← mul_div_assoc,mul_one,← mul_div_assoc,le_div_iff₀ hp]
        linarith
      _ = ∑ _i ∈ S, (2 : ℝ) * (1 / (k : ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, 2 * a i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlo i) (by norm_num)
  letI : Nonempty W := ⟨r⟩
  have h := round_squares_by_cut hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    k hk a ha hu (fun g hg _ => hcut g hg)
  exact ⟨hx, rounded_hull hx h, rounded_tour hn r c cs cz ct (h c)⟩

/-- Use the smaller of the two cut bounds for a common light weight. -/
theorem square_common_four_thirds (k : ℕ) (hk : 4 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (a : ℝ)
    (ha : min (6 - 6 / (Fintype.card F : ℝ)) (5 - 2 / (Fintype.card F : ℝ)) /
      (4 * (k : ℝ)) ≤ a)
    (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  letI : Nonempty F := ⟨pi r⟩
  let n := (Fintype.card F : ℝ)
  let t := min (6 - 6 / n) (5 - 2 / n)
  let b := t / (4 * (k : ℝ))
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast (Fintype.card_pos (α := F))
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : 0 < n := by linarith
  have ht : 0 ≤ t := le_min
    (sub_nonneg.mpr ((div_le_iff₀ hn0).mpr (by linarith)))
    (sub_nonneg.mpr ((div_le_iff₀ hn0).mpr (by linarith)))
  have hb : 0 ≤ b := by unfold b; positivity
  have hbc (g : F → Bool) (hg : ∃ i j, g i ≠ g j) :
      t / 4 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then b else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcut g hg)) hb)
    apply le_of_eq
    unfold b
    field_simp
    ring
  have hu' : 2 * ((k : ℝ) - 1) / (k : ℝ)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) - 2)]
  refine square_interpolate (b := b) ha hu r c ?_ ?_
  · by_cases hsmall : Fintype.card F ≤ 3
    · have hnf : n ≤ 3 := by unfold n; exact_mod_cast hsmall
      have he : t = 6 - 6 / n := by
        apply min_eq_left
        have h4 : 1 ≤ 4 / n := (le_div_iff₀ hn0).mpr (by linarith)
        simp only [div_eq_mul_inv] at h4 ⊢
        linarith
      have hbu : b ≤ 1/4 := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr
        have h2 : 2 ≤ 6 / n := (le_div_iff₀ hn0).mpr (by linarith)
        linarith
      have hd (p q : W) : 0 ≤ c p q := by linarith [ct p q p,cz p,cs p q]
      refine light_tree_four_thirds hs hM hH hL hc hv hw (fun _ => b) (fun _ => hb)
        (fun _ => hbu) ?_ hn r c cs hd
      intro g hg
      have h := hbc g hg
      rw [← sum_filter] at h ⊢
      rw [← mul_sum]
      change 3 - 3 / n ≤ _
      simp only [div_eq_mul_inv] at he ⊢
      linarith
    have hlarge : t = 5 - 2 / n := by
      have hnf : (4 : ℝ) ≤ n := by unfold n; exact_mod_cast (show 4 ≤ Fintype.card F by omega)
      apply min_eq_right
      have h4 : 4 / n ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
      simp only [div_eq_mul_inv] at h4 ⊢
      linarith
    have hbu : b ≤ 3/8 := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr
      linarith [show 0 ≤ (2 : ℝ) / n by positivity]
    exact square_reserve_four_thirds hs hM hH hL hMi hHi he hc hcomm hv hw
      (fun _ => b) (fun _ => hb) (fun _ => hbu)
      (fun g hg => by rw [← show t = 5 - 2 / (Fintype.card F : ℝ) from hlarge]; exact hbc g hg) hn r c cs cz ct
  exact (square_cut_four_thirds hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    k (by omega) hcut (fun _ => 1/2) (fun _ => hu') (fun _ => le_rfl) hn r c cs cz ct).2.2

#print axioms square_cut_four_thirds
#print axioms square_common_four_thirds

end FundamentalMatch
