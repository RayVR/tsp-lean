import SquareConnection
import SquareLightTree
import MetricOddJoin
import ThirdConnection

/-!
# Two connections and a parity correction

A connected set of switches gives the first tour.
The second tour uses a connection on all cities and a join.
The parity correction can use a different capacity from the connections.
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
/-- The switch tour and a second connection use different parts of the capacity.
A feasible square table supplies the parity correction. -/
theorem square_parity_mix (a y z t : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1/2)
    (hl : ∀ i, z i + t i ≤ 4 * a i - y i) (hu : ∀ i, 4 * a i - y i ≤ 3/2)
    (u : I → ℝ) (hp : ∀ i, 0 ≤ u i) (d : ℝ) (hd : 0 ≤ d)
    (hbudget : d * Fintype.card F + 2 * ∑ i, u i ≤ 2)
    (hzcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      2 - d ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
        then z i + u i else 0)
    (htcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then t i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u)
    (htour : ∃ l, IsTour r l ∧ pathCost c r l r ≤ objective c (squareTable v M H L y)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let j (i : I) := max (t i) (4 * a i - y i - 1)
  let b (i : I) := (4 * a i - y i - j i) / 2
  have hj (i : I) : t i ≤ j i := le_max_left _ _
  have hj' (i : I) : j i ≤ 1/2 := max_le (ht' i) (by linarith [hu i])
  have hzb (i : I) : z i ≤ 2 * b i := by
    have he : j i ≤ 4 * a i - y i - z i :=
      max_le (by linarith [hl i]) (by linarith [hz' i])
    unfold b
    linarith
  have hb' (i : I) : b i ≤ 1/2 := by
    have h : 4 * a i - y i - 1 ≤ j i := le_max_right _ _
    unfold b
    linarith
  have hx : SubtourFeasible (squareTable v M H L j) := by
    rw [square_subtour_iff hs hM hH hL hMi hHi he hc hcomm hv hw j
      (fun i => (ht i).trans (hj i)) hj']
    intro g hg
    have h := htcut g hg
    rw [← sum_filter] at h ⊢
    rw [← mul_sum]
    have := h.trans (sum_le_sum fun i _ => hj i)
    linarith
  have hnon (p q : W) : 0 ≤ c p q := by linarith [ct p q p,cz p,cs p q]
  obtain ⟨T,hT,hcT⟩ := square_connection hs hM hH hL hMi hHi he hc hcomm hv hw b
    (fun i => by linarith [hz i,hzb i]) hb' u hp d hd hbudget
    (fun g hg => (hzcut g hg).trans (sum_le_sum fun i _ => by split <;> linarith [hzb i]))
    c hnon
  obtain ⟨l,hl,hl'⟩ := metric_parity_tour hx T hT r c cs cz ct
  obtain ⟨q,hq,hq'⟩ := htour
  have hcost : pathCost c r q r + 2 * pathCost c r l r ≤
      4 * objective c (squareTable v M H L a) := by
    obtain ⟨w,_,h⟩ := square_objective v M H L c
    have hprice : (∑ i, y i * w i) + 2 * (∑ i, b i * w i) + (∑ i, j i * w i) =
        4 * ∑ i, a i * w i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold b; ring
    rw [h] at hq' hcT hl' ⊢
    linarith
  rcases le_total (pathCost c r q r) (pathCost c r l r) with h | h
  · exact ⟨q,hq,by linarith⟩
  exact ⟨l,hl,by linarith⟩

/-- The capacity `z` pays for a connected set of switches and a second connection.
The table with light weights `t` pays for the parity correction. -/
theorem square_split_bound (a z t : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1/2)
    (ha : ∀ i, 2 * z i + t i ≤ 4 * a i) (hu : ∀ i, a i ≤ 3/8)
    (u : I → ℝ) (hp : ∀ i, 0 ≤ u i) (d : ℝ) (hd : 0 ≤ d)
    (hbudget : d * Fintype.card F + 2 * ∑ i, u i ≤ 2)
    (hzcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      2 - d ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
        then z i + u i else 0)
    (htcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then t i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  obtain ⟨w,_,h⟩ := square_objective v M H L c
  let y (i : I) := if w i < 0 then 0 else z i
  have hy (i : I) : 0 ≤ y i ∧ y i ≤ z i := by
    unfold y
    split <;> simp [hz i]
  refine square_parity_mix hs hM hH hL hMi hHi he hc hcomm hv hw a y z t hz hz' ht ht'
    (fun i => by linarith [ha i,(hy i).2]) (fun i => by linarith [(hy i).1,hu i])
    u hp d hd hbudget hzcut htcut hn r c cs cz ct ?_
  have hcap (p : I → ℝ) (hpos : ∀ i, 0 ≤ p i) :
      ∃ T : Finset I, RailBridge.Connected (squareEnds v pi) T ∧
        (∑ i ∈ T, p i) ≤ ∑ i, z i * p i := by
    letI : Nonempty F := ⟨pi r⟩
    obtain ⟨T,hT,hc⟩ := RailBridge.discounted_connection (squareEnds v pi) ∅ z hz u hp d
      hd hbudget (fun g hg _ => hzcut g hg) p hpos
    exact ⟨T, by simpa using hT,hc⟩
  obtain ⟨l,hl,hcost⟩ := tree_price_tour hs hM hH hL hc hv hw z hcap hn r c cs w h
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
