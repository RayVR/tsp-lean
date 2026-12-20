import PairTurn
import CircleFee
import PaletteSelection
import SquarePairCost

/-!
# Unequal squares at the reciprocal degree

Each ordered pair of colors gives a set of cycles.
The forest bound pays for the switches, and the mean chord price pays for parity.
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
    (κ : (F × K) ≃ (I × Bool)) (χ : I → K)
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (hχ : ∀ z a, χ (κ (z,a)).1 = a)
    (hk : 4 ≤ Fintype.card K)

include hs hM hMi hHi hc hv hw hκ hχ hk

theorem palette_endpoint
    (hg : Connected (squareEnds v pi) univ)
    (hp : PartitionBounds (fun _ : K × K => squareEnds v pi) (palette χ)
      (paletteWeight (K := K)) (fun _ => 1/12))
    (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * objective c (table M H L (1 / (Fintype.card K : ℝ))) := by
  haveI : Nonempty F := ⟨pi r⟩
  let k : ℝ := Fintype.card K
  let w : I → ℝ := fun i => ∑ d, c (v (i,false,d)) (v (i,true,d))
  let heavy : I → ℝ := fun i => ∑ b, c (v (i,b,false)) (v (i,b,true))
  let m := (∑ p, c p (M p)) / 2
  let h := ∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))
  have hw' : ∀ i, 0 ≤ w i := by
    have hn : ∀ x y, 0 ≤ c x y := fun x y => by linarith [cz x, ct x y x, cs x y]
    exact fun i => sum_nonneg fun _ _ => hn _ _
  let Q : K → K → ℝ := fun a b => ∑ z, (∑ i, ∑ j, turnFee (fun a : K => fun d => v ((κ (z,a)).1,(κ (z,a)).2,d)) c a b i j) / 4
  obtain ⟨a, b, S, hab, hst, hf, hconn, hprice⟩ :=
    palette_select (squareEnds v pi) χ hk hg hp w hw' Q
      (m / 3 + (1 / 3 - 4 / (3 * k)) * h)
      (circle_fee_sum hM hMi hHi hc hv κ hκ hk c cs cz ct)
  obtain ⟨l, hl, hcost⟩ := pair_turn_tour hs hM hMi hHi hc hv κ χ hκ hχ a b hab S
    hst hf hconn r c cs cz ct
  refine ⟨l, hl, hcost.trans ?_⟩
  have hheavy : h = ∑ i, heavy i := Fintype.sum_prod_type _
  change m + h + (∑ i ∈ S, w i) + (∑ i ∈ palette χ (a,b), w i) / 2 + Q a b ≤
    4/3 * objective c (squareTable v M H L (fun _ => 1/k))
  have hobj : objective c (squareTable v M H L (fun _ => 1/k)) =
      m + ((1 - 1/k) * h + 1/k * ∑ i, w i) := by
    rw [square_pair_cost v M H L hv hw _ c cs, hheavy, mul_sum, mul_sum, ← sum_add_distrib]
  rw [hobj]
  change (∑ i ∈ S, w i) + (∑ i ∈ palette χ (a,b), w i) / 2 + Q a b ≤
    4 / (3 * k) * (∑ i, w i) + (m / 3 + (1 / 3 - 4 / (3 * k)) * h) at hprice
  rw [show 4 / (3 * k) = (4/3) * (1/k) by ring] at hprice
  linarith only [hprice]

#print axioms palette_endpoint

end FundamentalMatch
