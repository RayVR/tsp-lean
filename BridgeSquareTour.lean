import BridgeSquarePrice
import QuotientTwoEdges
import WeightedTourBudget
import RetainedSquares
import SquareFourThirds

/-!
# Unequal squares from two-edge-connected multigraphs

A quotient edge represents two light sides. Use half of each edge multiplicity
in a two-edge-connected multigraph. The comparison only needs nonnegative prices.
The half-square theorem then applies to each metric on the cities.
-/

namespace FundamentalMatch

open Finset FractionalCuts RailBridge TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hv hw

variable (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)

include hMH hML hHL

omit [DecidableEq F] in
theorem two_edge_square_tour
    (a : I → ℝ) (hu : ∀ i, a i ≤ 1/2)
    (hprice : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧
        (∀ g : F → Bool, (∃ x y, g x ≠ g y) →
          1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then b i else 0) ∧
        (∑ i, b i * w i) ≤ ∑ i, a i * w i)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  obtain ⟨w,_,h⟩ := square_objective v M H L c
  obtain ⟨t,ht,hx,hle⟩ := bridge_square_price hs hM hH hL hMi hHi he hc hv hw hn r a hu hprice w
  obtain ⟨_,_,_,hp⟩ := retained_squares hMH hML hHL hv hw ht hx
  obtain ⟨l,hl,hcost⟩ := hp.four_thirds hn r c cs cz ct
  refine ⟨l,hl,hcost.trans ?_⟩
  rw [h,h]
  linarith

/-- A cut threshold without an individual lower bound on the light weights. -/
theorem wide_square_tour (hF : 3 ≤ Fintype.card F)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1/2)
    (hcut : ∀ g : F → Bool, (∃ x y, g x ≠ g y) →
      3 / 2 - 1 / (Fintype.card F : ℝ) ≤
        ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then a i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  have hd (i) : (squareEnds v pi i).1 ≠ (squareEnds v pi i).2 := by
    have h := he (v (i,false,false))
    rw [hw] at h
    exact Ne.symm h
  have hall : Connected (squareEnds v pi) univ := by
    intro g hg x y
    by_contra hxy
    have h := hcut g ⟨x,y,hxy⟩
    rw [sum_eq_zero (fun i _ => if_neg (not_not.mpr (hg i (mem_univ i))))] at h
    have hp := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
      (by exact_mod_cast hF : (3:ℝ) ≤ Fintype.card F)
    linarith
  have ht := weighted_tour_budget _ (pi r) hF hd a ha hcut
  exact two_edge_square_tour hs hM hH hL hMi hHi he hc hv hw hMH hML hHL a hu
    (tour_two_edges _ (pi r) hall a ha ht) hn r c cs cz ct

#print axioms two_edge_square_tour
#print axioms wide_square_tour

end FundamentalMatch
