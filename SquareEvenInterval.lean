import SquareJoinLaw
import SquareConnectivity

/-!
# The full interval for a common weight

A quotient law with sufficient probability of even degrees reaches the minimum feasible light weight.
The half-weight theorem gives the other endpoint.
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

/-- The common weight can equal the reciprocal degree for all quotient orders. -/
theorem square_even_interval (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    {R : Type} [Fintype R] (w : R → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (T : R → Finset I) (hT : ∀ s, RailBridge.Connected (squareEnds v pi) (T s))
    (hmean : ∀ i, (∑ s, w s * if i ∈ T s then (1:ℝ) else 0) ≤ 2 / (k : ℝ))
    (A : Finset R) (heven : ∀ s ∈ A, ∀ g : F → Bool,
      Even ((T s).filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hA : 1 - 2 / (Fintype.card F : ℝ) ≤ ∑ s ∈ A, w s)
    (a : ℝ) (ha : 1 / (k:ℝ) ≤ a) (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  letI : Nontrivial F := ⟨pi (L r),pi r,he r⟩
  have hF : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  refine square_interpolate (b := 1 / k) ha hu r c ?_ ?_
  · refine square_even_mass hs hM hH hL hMi hHi he hc hcomm hv hw k hk hcut hsize
      w hw0 hw1 T hT hmean A heven _ hA (fun _ => 1/k) ?_ ?_ hn r c cs cz ct
    · intro i
      apply le_of_eq
      ring
    intro i
    have hF' : 2 / (Fintype.card F : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hF
    rw [← mul_div_assoc,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hk0]
    linarith
  have hu' : 2 * ((k : ℝ) - 1) / (k : ℝ)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) - 2)]
  exact (square_cut_four_thirds hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    k hk hcut (fun _ => 1/2) (fun _ => hu') (fun _ => le_rfl) hn r c cs cz ct).2.2

#print axioms square_even_interval

end FundamentalMatch
