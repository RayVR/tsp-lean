import PaletteEndpoint
import PaletteBound
import SquarePacking
import SquareConnectivity

/-!
# The full interval for a quotient with a proper edge coloring

The cut condition tests only cuts that preserve a union of two colors.
The proof permits more than one cycle in each pair of colors.
-/

namespace FundamentalMatch

open Finset TSPRealTours FractionalCuts RailBridge

variable {I W F K : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw

/-- The cost estimate at the reciprocal degree extends to each larger light weight through one half. -/
theorem interval_of_endpoint (k : ℕ) (hk : 4 ≤ k)
    (hcut : ∀ f : F → Bool, (∃ i j, f i ≠ f j) →
      k ≤
        (univ.filter fun i => f (squareEnds v pi i).1 ≠ f (squareEnds v pi i).2).card)
    (a : ℝ) (ha : 1 / (k : ℝ) ≤ a) (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    (Connected (squareEnds v pi) univ → ∃ l, IsTour r l ∧
      pathCost c r l r ≤ 4/3 * objective c (table M H L (1 / (k : ℝ)))) →
    SubtourFeasible (table M H L a) ∧
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  haveI : Nonempty F := ⟨pi r⟩
  intro hend
  have hk3 : 3 ≤ k := le_trans (by decide : 3 ≤ 4) hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hg : Connected (squareEnds v pi) univ :=
    connected_of_three_cut _ fun f hf => hk3.trans (hcut f hf)
  constructor
  · change SubtourFeasible (squareTable v M H L (fun _ => a))
    rw [square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw _
      (fun _ => le_trans (by positivity) ha) (fun _ => hu)]
    intro f hf
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hs' : (k : ℝ) ≤
        ((univ.filter fun i => f (squareEnds v pi i).1 ≠ f (squareEnds v pi i).2).card : ℝ) :=
      Nat.cast_le.mpr (hcut f hf)
    have h := (div_le_iff₀ hk0).mp ha
    have h0 := (show (0 : ℝ) ≤ 1 / k by positivity).trans ha
    nlinarith [mul_le_mul_of_nonneg_right hs' h0]
  · refine square_interpolate ha hu r c ?_ ?_
    · exact hend hg
    · have hu' : 2 * ((k : ℝ) - 1) / (k : ℝ)^2 ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((k : ℝ) - 2)]
      exact (square_cut_four_thirds hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
        k hk3 hcut (fun _ => 1/2) (fun _ => hu') (fun _ => le_rfl) hn r c cs cz ct).2.2

#print axioms interval_of_endpoint

/-- The light weight can equal the reciprocal degree. If a cut omits two colors,
its minimum size is six times the number of other colors. -/
theorem palette_interval
    (κ : (F × K) ≃ (I × Bool)) (χ : I → K)
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (hχ : ∀ z a, χ (κ (z,a)).1 = a)
    (hk : 4 ≤ Fintype.card K)
    (hcut : ∀ f : F → Bool, (∃ i j, f i ≠ f j) →
      Fintype.card K ≤
        (univ.filter fun i => f (squareEnds v pi i).1 ≠ f (squareEnds v pi i).2).card)
    (hwidth : ∀ a b : K, a ≠ b → ∀ f : F → Bool, PathSubtour.Nonconstant f →
      (∀ i ∈ palette χ (a,b), f (squareEnds v pi i).1 = f (squareEnds v pi i).2) →
      6 * (Fintype.card K - 2) ≤
        (univ.filter fun i => f (squareEnds v pi i).1 ≠ f (squareEnds v pi i).2).card)
    (a : ℝ) (ha : 1 / (Fintype.card K : ℝ) ≤ a) (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    SubtourFeasible (table M H L a) ∧
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  haveI : Nonempty F := ⟨pi r⟩
  refine interval_of_endpoint hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    _ hk hcut a ha hu hn r c cs cz ct fun hg => ?_
  exact palette_endpoint hs hM hMi hHi hc hv hw κ hκ hk χ hχ hg
    (palette_bound _ χ hk hg hwidth) r c cs cz ct

#print axioms palette_interval

end FundamentalMatch
