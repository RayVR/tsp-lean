import SquareJoinLaw
import CyclicFactor
import CyclicPrice

/-!
# Unequal squares from even walks on the heavy circles

An even walk needs no parity correction across a union of circles.
A change in the relative weights of the two tours pays for the extra edges.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours RailBridge.Join

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- A price bound for a connected even multiset on the quotient suffices. -/
theorem square_even_price (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hconn : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ T : Finset (I × Fin 3), RailBridge.Connected (fun z => squareEnds v pi z.1) T ∧
        (∀ g : F → Bool, Even (T.filter fun z =>
          g (squareEnds v pi z.1).1 ≠ g (squareEnds v pi z.1).2).card) ∧
        (∑ z ∈ T, w z.1) ≤ (2 + ε) / (k : ℝ) * ∑ i, w i)
    (a : I → ℝ)
    (ha : ∀ i, ((k : ℝ) + 3 * ε) * ((2 - 2 / (Fintype.card F : ℝ)) / k) + (2 + ε)
      ≤ 4 * (k + ε) * a i)
    (hu : ∀ i, 4 * ((k : ℝ) + ε) * a i ≤
      (k + 3 * ε) * ((2 - 2 / (Fintype.card F : ℝ)) / k) + (2 + ε) + k / 2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let p := (2 - 2 / (Fintype.card F : ℝ)) / k
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨j,hj,hj',heq⟩ := cyclic_prices k ε p hkp a ha hu
  let h (i : I) := ∑ e, c (v (i,e,false)) (v (i,e,true))
  let l (i : I) := ∑ e, c (v (i,false,e)) (v (i,true,e))
  let m := (∑ x, c x (M x)) / 2
  let f := fun x : I → ℝ => m + ∑ i, ((1 - x i) * h i + x i * l i)
  have hx (x) : objective c (squareTable v M H L x) = f x :=
    square_pair_cost v M H L hv hw x c cs
  have cn (x y : W) : 0 ≤ c x y := by linarith [cs x y,cz x,ct x y x]
  have hl (i : I) : 0 ≤ l i := sum_nonneg fun _ _ => cn _ _
  have hm : 0 ≤ m := div_nonneg (sum_nonneg fun _ _ => cn _ _) (by norm_num)
  obtain ⟨T,hT,hpar,hb⟩ := hconn l hl
  obtain ⟨L₂,h₂,hcost₂⟩ := square_odd_lift hs hM hH hL hMi hHi he hc hcomm hv hw
    k (by omega) hcut hsize Prod.fst T hT j hj hj'
    (fun g h => False.elim ((Nat.not_even_iff_odd.mpr h) (hpar g))) r c cs cz ct
  rw [hx] at hcost₂
  have h2 : pathCost c r L₂ r ≤ m + (1 - 1/(k:ℝ)) * (∑ i, h i) +
      (2 + ε) / k * (∑ i, l i) / 2 + f j / 2 :=
    hcost₂.trans (add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right hb (by norm_num))) le_rfl)
  obtain ⟨_,⟨_,_,L₁,h₁,hcost₁⟩,hle⟩ := minimum_of_mixture
    (square_tree_hull hs hM hH hL hMi hHi hc hv hw k hk hcut hsize hn r) c
  have h1 : pathCost c r L₁ r ≤ f (fun _ => p) := (hcost₁ c cs).symm.trans_le (hle.trans_eq (hx _))
  have hleft : 0 < (k : ℝ) + 3 * ε := by positivity
  have hright : 0 < 2 * (k : ℝ) := by positivity
  have hsum := (add_le_add (mul_le_mul_of_nonneg_left h1 hleft.le)
    (mul_le_mul_of_nonneg_left h2 hright.le)).trans
      (cyclic_price k ε p hkp hε a h l j heq m hm)
  change _ ≤ 4 * ((k:ℝ) + ε) * f a at hsum
  rw [hx]
  by_cases ht : pathCost c r L₁ r ≤ 4/3 * f a
  · exact ⟨L₁,h₁,ht⟩
  refine ⟨L₂,h₂,?_⟩
  by_contra! hgt
  apply (not_lt_of_ge hsum)
  apply lt_of_eq_of_lt _ (add_lt_add (mul_lt_mul_of_pos_left (lt_of_not_ge ht) hleft)
    (mul_lt_mul_of_pos_left hgt hright))
  ring

#print axioms square_even_price

/-- Large cuts between cycles of every spanning two-factor lower the weight threshold. -/
theorem square_cyclic (k d : ℕ) (hk : 3 ≤ k) (hke : Even k) (hd : 4 ≤ d)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hreg : ∀ q : F → ℕ, (∑ i, (q (squareEnds v pi i).1 + q (squareEnds v pi i).2)) =
      k * ∑ u, q u)
    (width : FactorWidth (squareEnds v pi) d) (a : I → ℝ)
    (ha : let ε := RailBridge.Join.excess k (Fintype.card F) d
          ∀ i, ((k : ℝ) + 3 * ε) * ((2 - 2 / (Fintype.card F : ℝ)) / k) + (2 + ε)
            ≤ 4 * (k + ε) * a i)
    (hu : let ε := RailBridge.Join.excess k (Fintype.card F) d
          ∀ i, 4 * ((k : ℝ) + ε) * a i ≤
            (k + 3 * ε) * ((2 - 2 / (Fintype.card F : ℝ)) / k) + (2 + ε) + k / 2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nonempty F := ⟨pi r⟩
  have hsize : 2 * Fintype.card I = k * Fintype.card F := by
    simpa [mul_comm] using hreg (fun _ => 1)
  have hg (i) : (squareEnds v pi i).1 ≠ (squareEnds v pi i).2 := by
    have h := he (v (i,false,false))
    rw [hw] at h
    exact h.symm
  have hε := excess_nonneg hk (show 1 ≤ Fintype.card F from Fintype.card_pos) d
  refine square_even_price hs hM hH hL hMi hHi he hc hcomm hv hw k hk hcut hsize _
    hε ?_ a ha hu hn r c cs cz ct
  obtain ⟨h,rfl⟩ := hke
  exact width.connection hd (by omega) hg hreg hcut

#print axioms square_cyclic

end FundamentalMatch
