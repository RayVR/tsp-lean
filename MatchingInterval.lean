import MatchingEndpoint
import DifferencePartition
import EvenSlots
import PaletteInterval

/-!
# The full interval for a quotient of even order

The stronger cut bound applies only if each side contains a cycle.
The perfect matching law follows from the odd cut inequalities.
-/

namespace FundamentalMatch

open Finset TSPRealTours FractionalCuts RailBridge

variable {I W F : Type} {k : ℕ} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw

/-- For even order and the stated cut bounds, two independent perfect matchings suffice. -/
theorem matching_interval
    (κ : (F × Fin k) ≃ (I × Bool))
    (hκ : ∀ z i, pi (v ((κ (z,i)).1, (κ (z,i)).2, false)) = z)
    (hk : 4 ≤ k) (heven : Even (Fintype.card F))
    (hcut : ∀ f : F → Bool, PathSubtour.Nonconstant f → k ≤ boundary (squareEnds v pi) f)
    (D : ℝ) (hD : (k : ℝ) ≤ D)
    (hd : 6 * ((k : ℝ) - 1) * ((k : ℝ) - 2) ≤ ((k : ℝ) - 3) * D)
    (hwide : ∀ f : F → Bool, DenseSide (squareEnds v pi) f false →
      DenseSide (squareEnds v pi) f true → D ≤ boundary (squareEnds v pi) f)
    (a : ℝ) (ha : 1 / (k : ℝ) ≤ a) (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    SubtourFeasible (table M H L a) ∧
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  haveI : Nonempty F := ⟨pi r⟩
  refine interval_of_endpoint hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    k hk ?_ a ha hu hn r c cs cz ct fun hg => ?_
  · intro f hf
    simpa [boundary, jump, Finset.card_filter, ite_not] using hcut f hf
  have heq : ∀ i b, pi (v (i,b,false)) = (κ.symm (i,b)).1 := by
    intro i b
    simpa using hκ (κ.symm (i,b)).1 (κ.symm (i,b)).2
  have hends : ∀ i, squareEnds v pi i =
      ((κ.symm (i,false)).1, (κ.symm (i,true)).1) := by
    intro i
    simp only [squareEnds, heq]
  have hloop : ∀ i, (κ.symm (i,false)).1 ≠ (κ.symm (i,true)).1 := by
    intro i
    rw [← heq, ← heq, ← show L (v (i,false,false)) = v (i,true,false) from hw i false false]
    exact (he _).symm
  obtain ⟨J, _, _, A, s, hm, hf⟩ := CyclePorts.even_order_law (by omega : 0 < k) κ.symm heven
    hloop (fun f h => by simpa only [boundary, hends] using hcut f h)
  simp only [Equiv.symm_symm] at hm
  have hslots : ∀ z t, Fintype.card (Fin k) * (univ.filter fun j => s j z = t).card =
      Fintype.card J := by
    intro z t
    simpa only [Fintype.card_fin, hm, eq_comm (a := t)] using hf (κ (z,t)).1
  have hk' : 4 ≤ Fintype.card (Fin k) := by simpa using hk
  have hp := difference_partition (squareEnds v pi) hk' A s hslots κ hends hm D
    (by simpa using hD) (by simpa using hd) (by simpa using hcut) hwide
  simpa only [Fintype.card_fin] using
    matching_endpoint hs hM hMi hHi hc hv hw κ hκ hk' A s hm (by simpa using hf) hslots hg hp r c cs cz ct

#print axioms matching_interval

end FundamentalMatch
