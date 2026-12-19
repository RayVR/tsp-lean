import CommonLightCut
import SquareReserve

/-!
# Unequal squares with two families of narrow cuts

Each cut below five quarters must contain one of two sets of edges.
Each of these sets can have light weight as low as one sixteenth.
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

/-- Two sets of edges cover all deficits below five quarters. -/
theorem square_narrow_tour (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 3/8)
    (J K : Finset I) (hJ : (1 : ℝ) / 16 ≤ ∑ i ∈ J, a i)
    (hK : (1 : ℝ) / 16 ≤ ∑ i ∈ K, a i)
    (hcut : ∀ g : F → Bool, (∃ p q, g p ≠ g q) →
      1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then a i else 0)
    (hweak : ∀ g : F → Bool, (∃ p q, g p ≠ g q) →
      (∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then a i else 0) < 5/4 →
      (∀ i ∈ J, g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2) ∨
      (∀ i ∈ K, g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2))
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  obtain ⟨u,hp,h2,hprice,hcap,haug⟩ :=
    RailBridge.two_light_cuts _ a ha J K hJ hK hcut hweak
  exact square_discount_tour hs hM hH hL hMi hHi he hc hcomm hv hw a ha hu u hp
    0 le_rfl (by norm_num) (by simpa using h2) (fun i => by linarith [hprice i])
    (fun i => by linarith [hu i,hcap i]) (by simpa using haug) hn r c cs cz ct

#print axioms square_narrow_tour

end FundamentalMatch
