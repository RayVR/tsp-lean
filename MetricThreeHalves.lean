import MetricOddJoin
import CombPieces
import SubtourConnection

/-!
# A finite-size metric tour bound

The connected set costs at most `1 - 1/n` times the objective.
The parity correction costs at most half the objective.
The two bounds can use different subtour points.
-/

namespace FractionalCuts

open Finset TSPRealTours

/-- The Christofides bound with the finite-size correction. -/
theorem metric_three_halves {W : Type} [Fintype W] [DecidableEq W]
    {x : W → W → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q s, c p s ≤ c p q + c q s) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (3/2 - 1 / (Fintype.card W : ℝ)) * objective c x := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd (p q : W) : 0 ≤ c p q := by linarith [ct p q p,cz p,cs p q]
  obtain ⟨T,hT,hcost⟩ := subtour_connection hx c hd
  obtain ⟨l,hl,h⟩ := metric_parity_tour hx T hT r c cs cz ct
  exact ⟨l, hl, by linarith⟩

/-- A tour and a feasible point give the four-thirds bound at their 1 to 3 mixture. -/
theorem quarter_tour_bound {W : Type} [Fintype W] [DecidableEq W]
    {x : W → W → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q s, c p s ≤ c p q + c q s) {a : ℝ}
    (ha : ∃ l, IsTour r l ∧ pathCost c r l r ≤ a) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (a + 3 * objective c x) / 3 := by
  obtain ⟨l,hl,h⟩ := ha
  obtain ⟨q,hq,hcost⟩ := metric_three_halves hx hn r c cs cz ct
  have hd (p q : W) : 0 ≤ c p q := by linarith [ct p q p,cz p,cs p q]
  have hnonneg := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card W : ℝ))
    (objective_nonneg_of_entries hx hd)
  rcases le_total a (3/2 * objective c x) with h' | h'
  · exact ⟨l,hl,by linarith⟩
  exact ⟨q,hq,by linarith⟩

#print axioms metric_three_halves
#print axioms quarter_tour_bound

end FractionalCuts
