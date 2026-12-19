import HexagonAxisWalk
import HexagonAverage
import HexagonChoose
import HexagonFeasible

/-!
# Independent weights on the squares of a cubic expansion

The four side costs give the price of each square.
For a 3-edge-connected quotient, each square has its own light weight in `[3/8,1/2]`.
A larger charge budget lowers the threshold.
-/

namespace Hexagon

open Finset RailBridge FractionalCuts TSPRealTours FundamentalMatch

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)

include hc

theorem Wiring.variable_four_thirds [DecidableEq E]
    {k : ℕ} (hk : 4 ≤ k) (hb : w.charges k)
    (a : E → ℝ) (ha : ∀ e, ((k : ℝ)+2) / (4*k) ≤ a e) (hu : ∀ e, a e ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j l, c i l ≤ c i j + c j l) :
    ∃ l, IsTour u l ∧
      pathCost c u l u ≤ 4/3 * objective c (squareTable w.square step heavy w.light a) := by
  let d : Label V E → ℝ := fun t => c (w.link t).1 (w.link t).2
  have hd : ∀ t, 0 ≤ d t := by
    intro t
    have ht := ct (w.link t).1 (w.link t).2 (w.link t).1
    rw [cz, cs (w.link t).2] at ht
    exact nonneg_of_mul_nonneg_right (show 0 ≤ 2 * d t by rwa [two_mul]) (by norm_num)
  obtain ⟨P,m,hm,hs,hP,hcost⟩ := w.choose_estimate hc hk d hd a ha hu hb
  choose h hh using fun v => (hP v).exists
  have hp (v : V) (i : Slot) : w.edge v i ∈ P ↔ i = h v :=
    ⟨fun hi => (hP v).unique hi (hh v), by rintro rfl; exact hh v⟩
  have hs' (v : V) (i : Slot) : m (w.edge v i) = 1 ↔ i ≠ h v :=
    (hs _).trans (not_congr (hp v i))
  obtain ⟨b,r,z,hb',hprice⟩ := w.cheap_axis hc d hd P h hp m hm.bound hs
  obtain ⟨l,hl,ht⟩ := Walk.axis_tour h b r z hb' hm hs' u
  refine ⟨l,hl,?_⟩
  rw [w.objective_variable a c cs]
  exact (ht c cs cz ct).trans (hprice.trans hcost)

/-- A subtour point and a tour bound with no charge hypothesis. -/
theorem Wiring.independent_squares
    (a : E → ℝ) (ha : ∀ e, 3/8 ≤ a e) (hu : ∀ e, a e ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j l, c i l ≤ c i j + c j l) :
    let x := squareTable w.square step heavy w.light a
    SubtourFeasible x ∧ ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c x := by
  classical
  exact ⟨w.variable_feasible hc a (fun e => le_trans (by norm_num) (ha e)) hu,
    w.variable_four_thirds hc (le_refl 4) w.charges_four a
      (fun e => le_trans (by norm_num) (ha e)) hu u c cs cz ct⟩

#print axioms Wiring.variable_four_thirds
#print axioms Wiring.independent_squares

end Hexagon
