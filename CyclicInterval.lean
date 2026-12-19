import CyclicSquares
import SquareConnectivity

/-!
# Common weights from the two-factor bound

The two-factor estimate gives one endpoint. Interpolation with the half-weight
tour gives every larger common weight up to one half.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours RailBridge.Join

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

/-- A common light weight may range from the two-factor threshold to one half. -/
theorem square_cyclic_interval (k d : ℕ) (hk : 3 ≤ k) (hke : Even k) (hd : 4 ≤ d)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hreg : ∀ q : F → ℕ, (∑ i, (q (squareEnds v pi i).1 + q (squareEnds v pi i).2)) =
      k * ∑ u, q u)
    (width : FactorWidth (squareEnds v pi) d) (a : ℝ)
    (ha : let ε := RailBridge.Join.excess k (Fintype.card F) d
          (((k : ℝ) + 3 * ε) * ((2 - 2 / (Fintype.card F : ℝ)) / k) + (2 + ε)) /
            (4 * (k + ε)) ≤ a)
    (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  let ε := RailBridge.Join.excess k (Fintype.card F) d
  let p := (2 - 2 / (Fintype.card F : ℝ)) / k
  let b := (((k:ℝ) + 3 * ε) * p + (2 + ε)) / (4 * (k + ε))
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  letI : Nonempty F := ⟨pi r⟩
  have hε : 0 ≤ ε := excess_nonneg hk Fintype.card_pos d
  have hb : 4 * ((k:ℝ) + ε) * b = (k + 3 * ε) * p + (2 + ε) :=
    mul_div_cancel₀ _ (by positivity)
  refine square_interpolate (b := b) ha hu r c ?_ ?_
  · exact square_cyclic hs hM hH hL hMi hHi he hc hcomm hv hw k d hk hke hd hcut hreg
      width (fun _ => b) (fun _ => hb.ge)
      (fun _ => hb.le.trans (le_add_of_nonneg_right (by positivity))) hn r c cs cz ct
  have hu' : 2 * ((k : ℝ) - 1) / (k : ℝ)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) - 2)]
  exact (square_cut_four_thirds hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    k hk hcut (fun _ => 1/2) (fun _ => hu') (fun _ => le_rfl) hn r c cs cz ct).2.2

#print axioms square_cyclic_interval

end FundamentalMatch
