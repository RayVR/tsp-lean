import CircleMean
import CircleTour

/-!
# A distribution of switches, links and deletions

The three estimates on the mean costs refer to the matching, the heavy sides and the light sides.
Each square can have a different light weight.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- Mean bounds on the three edge classes suffice for four thirds. -/
theorem circle_law {R : Type} [Fintype R] (w : R → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (U : R → Finset F) (S T : R → Finset I) (D : R → Finset (I × Bool))
    (a : I → ℝ)
    (hγ : ∀ x, (∑ s, w s * if x ∈ U s then (1:ℝ) else 0) ≤ 2/3)
    (hheavy : ∀ i b, (∑ s, w s * ((if i ∉ S s ∧ (i,b) ∉ D s then (1:ℝ) else 0) +
      (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2)) ≤ (4/3) * (1 - a i))
    (hlight : ∀ i, (∑ s, w s * ((if i ∈ S s then (1:ℝ) else 0) +
      (if i ∈ T s then (1:ℝ) else 0) / 2)) ≤ (4/3) * a i)
    (hDS : ∀ s, ∀ x ∈ D s, x.1 ∉ S s)
    (hd : ∀ s, ∀ x ∈ D s, pi (v (x.1,x.2,false)) ∈ U s)
    (hone : ∀ s, ∀ x ∈ D s, ∀ y ∈ D s,
      pi (v (x.1,x.2,false)) = pi (v (y.1,y.2,false)) → x = y)
    (hforest : ∀ s, ∀ J ⊆ S s, J.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T s, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (J.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : ∀ s, RailBridge.Connected (squareEnds v pi) (S s ∪ T s))
    (hT : ∀ s, ∀ i ∈ T s, (squareEnds v pi i).1 ∈ U s ∧ (squareEnds v pi i).2 ∈ U s)
    (heven : ∀ s, ∀ g : F → Bool, Even ((T s).filter fun i =>
      g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c (squareTable v M H L a) := by
  have cn : ∀ p q, 0 ≤ c p q := fun p q => by linarith [ct p q p, cz p, cs p q]
  have hmean := circle_mean_price (M := M) hv hw w hw1 U S T D a hγ hheavy hlight c cs cn
  obtain ⟨s, hs'⟩ := AverageRepair.exists_le_weighted_average
    (f := fun s => circlePrice pi v M (U s) (S s) (T s) (D s) c) hw0 hw1
  obtain ⟨l, hl, hcl⟩ := circle_tour hs hM hH hL hMi hHi he hc hcomm hv hw
    (U s) (S s) (T s) (D s) (hDS s) (hd s) (hone s) (hforest s) (hconn s) (hT s)
    (heven s) r c cs cz ct
  exact ⟨l, hl, hcl.trans (hs'.trans hmean)⟩

#print axioms circle_law

end FundamentalMatch
