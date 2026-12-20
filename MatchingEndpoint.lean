import PaletteEndpoint
import DifferenceSelect

/-!
# Unequal squares from two independent perfect matchings

The two endpoints of a common edge have no turn.
For each other edge in the two matchings, the tour uses one light side.
The partition bounds pay for a set of switches that connects all the circles.
-/

namespace FundamentalMatch

open Finset TSPRealTours FractionalCuts RailBridge

variable {I W F K : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (κ : (F × K) ≃ (I × Bool))
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (hk : 4 ≤ Fintype.card K)

include hs hM hMi hHi hc hv hw hκ hk

theorem matching_endpoint {J : Type} [Fintype J] [Nonempty J]
    (A : J → Finset I) (a : J → F → K)
    (hm : ∀ j z i, (κ (z,i)).1 ∈ A j ↔ i = a j z)
    (hf : ∀ e, Fintype.card K * (univ.filter fun j => e ∈ A j).card = Fintype.card J)
    (ha : ∀ z k, Fintype.card K * (univ.filter fun j => a j z = k).card = Fintype.card J)
    (hg : Connected (squareEnds v pi) univ)
    (hp : PartitionBounds (fun _ : J × J => squareEnds v pi)
      (fun x => symmDiff (A x.1) (A x.2)) (fun _ => 1 / (Fintype.card (J × J) : ℝ))
      (fun _ => ((Fintype.card K : ℝ) + 3) / (3 * (Fintype.card K : ℝ)^2)))
    (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * objective c (table M H L (1 / (Fintype.card K : ℝ))) := by
  haveI : Nonempty F := ⟨pi r⟩
  refine slot_endpoint hs hM hMi hHi hc hv hw κ hκ hk ?_ r c cs cz ct
  intro w hw' Q u hu hQ
  obtain ⟨j, j', S, hst, hforest, hconn, hprice⟩ :=
    difference_select (squareEnds v pi) hk A a hf ha hg hp w hw' Q u hu hQ
  refine ⟨a j, a j', symmDiff (A j) (A j'), fun i => decide (i ∈ A j'), S,
    ?_, ?_, ?_, hst, hforest, hconn, hprice⟩
  · intro z k
    simp only [Finset.mem_symmDiff, hm]
    by_cases h : a j z = a j' z
    · simp [h]
    · by_cases h' : k = a j z <;> simp [h, h']
  · intro z h
    simp [hm, h]
  · simp [hm]

#print axioms matching_endpoint

end FundamentalMatch
