import BridgeSquarePrice
import HalfPriceHull

/-!
# Two-edge connectivity characterizes the convex hull of half-square choices

The coordinates are the weights of the light pairs.
On the right, twice each coordinate gives the multiplicity of a quotient edge.
The equality of the two regions holds inside the box with upper bound one half.
-/

namespace FundamentalMatch

open Finset FractionalCuts

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hv hw

omit [DecidableEq F] in
theorem bridge_square_hull_iff
    (hn : 3 ≤ Fintype.card W) (r : W) (a : I → ℝ) (hu : ∀ i, a i ≤ 1/2) :
    a ∈ convexHull ℝ {b : I → ℝ | (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧
        SubtourFeasible (squareTable v M H L b)} ↔
    a ∈ convexHull ℝ {b : I → ℝ | (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧
        ∀ g : F → Bool, (∃ x y, g x ≠ g y) →
          1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then b i else 0} := by
  constructor
  · refine fun ha => convexHull_mono ?_ ha
    rintro b ⟨hb,hx⟩
    refine ⟨hb,fun g hg => ?_⟩
    have h := square_outer_min hs hMi hHi hv hw hx g hg
    rw [← sum_filter,← mul_sum] at h
    rw [← sum_filter]
    linarith
  intro ha
  rw [half_price_hull] at ha ⊢
  exact bridge_square_price hs hM hH hL hMi hHi he hc hv hw hn r a hu (fun w _ => ha w)

#print axioms bridge_square_hull_iff

end FundamentalMatch
