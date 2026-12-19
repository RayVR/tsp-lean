import SquareLightTree
import MetricThreeHalves

/-!
# Switches and parity correction on the same square table

Reserve part of the light weight for a connected set of switches.
The other part gives a feasible point for the metric matching bound.
The two constructions apply to the same metric.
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

omit [DecidableEq I] in
theorem square_parity_mix (a y : I → ℝ)
    (hy : ∀ i, y i ≤ 4 * a i) (hu : ∀ i, 4 * a i - y i ≤ 3/2)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      3 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then
        4 * a i - y i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u)
    (ht : ∃ l, IsTour r l ∧ pathCost c r l r ≤ objective c (squareTable v M H L y)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  let b (i : I) := (4 * a i - y i) / 3
  have hx : SubtourFeasible (squareTable v M H L b) := by
    rw [square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw b
      (fun i => div_nonneg (sub_nonneg.mpr (hy i)) (by norm_num))
      (fun i => by unfold b; linarith [hu i])]
    intro g hg
    have h := hcut g hg
    rw [← sum_filter] at h ⊢
    simp only [b, ← mul_sum, ← sum_div]
    linarith
  obtain ⟨l,hl,hm⟩ := quarter_tour_bound hx hn r c cs cz ct ht
  refine ⟨l,hl,hm.trans_eq ?_⟩
  obtain ⟨w,_,h⟩ := square_objective v M H L c
  have hprice : (∑ i, y i * w i) + 3 * (∑ i, b i * w i) = 4 * ∑ i, a i * w i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold b; ring
  rw [h,h,h]
  linarith

/-- Split the available weight between a connection and a subtour point.
A negative price needs no connection budget. -/
theorem square_split_bound (a z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (ha : ∀ i, z i ≤ 4 * a i) (hu : ∀ i, a i ≤ 3/8)
    (hcap : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      2 - 2 / (Fintype.card F : ℝ) ≤
        ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then z i else 0)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      3 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then
        4 * a i - z i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  obtain ⟨w,_,h⟩ := square_objective v M H L c
  let y (i : I) := if w i < 0 then 0 else z i
  have hy (i : I) : 0 ≤ y i ∧ y i ≤ z i := by
    unfold y
    split <;> simp [hz i]
  refine square_parity_mix hs hM hH hL hMi hHi he hc hcomm hv hw a y
    (fun i => (hy i).2.trans (ha i)) (fun i => by linarith [(hy i).1,hu i]) ?_
    hn r c cs cz ct ?_
  · intro g hg
    apply (hcut g hg).trans
    exact sum_le_sum fun i _ => by split <;> linarith [(hy i).2]
  obtain ⟨l,hl,hcost⟩ := tree_price_tour hs hM hH hL hc hv hw z hz hcap hn r c cs w h
  refine ⟨l,hl,hcost.trans_eq ?_⟩
  rw [h]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : w i < 0
  · simp [y,hi,max_eq_right hi.le]
  simp [y,hi,max_eq_left (le_of_not_gt hi)]

#print axioms square_parity_mix
#print axioms square_split_bound

end FundamentalMatch
