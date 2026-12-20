import PairTurn
import CircleFee
import PaletteSelection
import SquarePairCost

/-!
# Unequal squares at the reciprocal degree

The two slots can be equal on a subset of the circles.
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
    (κ : (F × K) ≃ (I × Bool))
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (hk : 4 ≤ Fintype.card K)

include hs hM hMi hHi hc hv hw hκ hk

omit [DecidableEq F] in
/-- A choice with the stated prices suffices. A circle with equal slots has no turn. -/
theorem slot_endpoint
    (choose : ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (Q : F → K → K → ℝ) (u : ℝ), 0 ≤ u →
      (∑ i, ∑ j, if i = j then 0 else ∑ z, Q z i j) ≤
        (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * u →
      ∃ (a b : F → K) (T : Finset I) (col : I → Bool) (S : Finset I),
        (∀ z k, (κ (z,k)).1 ∈ T ↔ a z ≠ b z ∧ (k = a z ∨ k = b z)) ∧
        (∀ z, a z ≠ b z → col (κ (z,a z)).1 = false) ∧
        (∀ z, a z ≠ b z → col (κ (z,b z)).1 = true) ∧
        Disjoint S T ∧
        (∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
          (∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
          Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card) ∧
        Connected (squareEnds v pi) (S ∪ T) ∧
        (∑ i ∈ S, w i) + (∑ i ∈ T, w i) / 2 +
          (∑ z, if a z = b z then 0 else Q z (a z) (b z)) ≤
            4 / (3 * (Fintype.card K : ℝ)) * (∑ i, w i) + u)
    (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * objective c (table M H L (1 / (Fintype.card K : ℝ))) := by
  let k : ℝ := Fintype.card K
  let w : I → ℝ := fun i => ∑ d, c (v (i,false,d)) (v (i,true,d))
  let heavy : I → ℝ := fun i => ∑ b, c (v (i,b,false)) (v (i,b,true))
  let m := (∑ p, c p (M p)) / 2
  let h := ∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))
  have hn : ∀ x y, 0 ≤ c x y := fun x y => by linarith [cz x, ct x y x, cs x y]
  have hw' : ∀ i, 0 ≤ w i := fun _ => sum_nonneg fun _ _ => hn _ _
  let Q : F → K → K → ℝ := fun z a b =>
    (∑ i, ∑ j, turnFee (fun t : K => fun d => v ((κ (z,t)).1,(κ (z,t)).2,d)) c a b i j) / 4
  have hu : 0 ≤ m / 3 + (1 / 3 - 4 / (3 * k)) * h := by
    have hk' : 4 ≤ k := by dsimp only [k]; exact_mod_cast hk
    have hp : 0 ≤ 1 / 3 - 4 / (3 * k) := by
      rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < 3 * k)]
      linarith
    exact add_nonneg (div_nonneg (div_nonneg (sum_nonneg fun _ _ => hn _ _) (by norm_num))
      (by norm_num)) (mul_nonneg hp (sum_nonneg fun _ _ => hn _ _))
  obtain ⟨a, b, T, col, S, hT, hA, hB, hst, hf, hconn, hprice⟩ :=
    choose w hw' Q _ hu (circle_fee_sum hM hMi hHi hc hv κ hκ hk c cs cz ct)
  obtain ⟨l, hl, hcost⟩ := partial_pair_tour hs hM hMi hHi hc hv κ hκ
    a b T col hT hA hB S hst hf hconn r c cs cz ct
  refine ⟨l, hl, hcost.trans ?_⟩
  have hheavy : h = ∑ i, heavy i := Fintype.sum_prod_type _
  change m + h + (∑ i ∈ S, w i) + (∑ i ∈ T, w i) / 2 +
    (∑ z, if a z = b z then 0 else Q z (a z) (b z)) ≤
    4/3 * objective c (squareTable v M H L (fun _ => 1/k))
  have hobj : objective c (squareTable v M H L (fun _ => 1/k)) =
      m + ((1 - 1/k) * h + 1/k * ∑ i, w i) := by
    rw [square_pair_cost v M H L hv hw _ c cs, hheavy, mul_sum, mul_sum, ← sum_add_distrib]
  rw [hobj]
  change (∑ i ∈ S, w i) + (∑ i ∈ T, w i) / 2 +
    (∑ z, if a z = b z then 0 else Q z (a z) (b z)) ≤
    4 / (3 * k) * (∑ i, w i) + (m / 3 + (1 / 3 - 4 / (3 * k)) * h) at hprice
  rw [show 4 / (3 * k) = (4/3) * (1/k) by ring] at hprice
  linarith only [hprice]

#print axioms slot_endpoint

variable (χ : I → K) (hχ : ∀ z a, χ (κ (z,a)).1 = a)
include hχ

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
  refine slot_endpoint hs hM hMi hHi hc hv hw κ hκ hk ?_ r c cs cz ct
  intro w hw' Q u _ hQ
  obtain ⟨a, b, S, hab, hst, hf, hconn, hprice⟩ :=
    palette_select (squareEnds v pi) χ hk hg hp w hw' (fun a b => ∑ z, Q z a b) u hQ
  refine ⟨fun _ => a, fun _ => b, palette χ (a,b), fun i => decide (χ i = b), S,
    by simp [palette, hχ, hab], by simp [hχ, hab], by simp [hχ], hst, hf, hconn, ?_⟩
  simpa only [if_neg hab] using hprice

#print axioms palette_endpoint

end FundamentalMatch
