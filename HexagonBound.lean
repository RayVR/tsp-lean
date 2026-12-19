import CubicCharges
import HexagonPriced
import HexagonEquivalence

/-!
# Four thirds for unequal squares on six-cycles

The interval starts at 3/8 for each 3-edge-connected cubic multigraph.
It starts at 1/3 if the matching cuts satisfy the six-unit charge condition.
-/

namespace Hexagon

open Finset RailBridge FractionalCuts TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)

include hc

theorem Wiring.charged_four_thirds [DecidableEq E]
    {k : ℕ} (hk : 4 ≤ k) (hb : w.charges k)
    {a : ℝ} (ha : ((k : ℝ)+2) / (4*k) ≤ a) (hu : a ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j l, c i l ≤ c i j + c j l) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point a) := by
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hn : 3 ≤ Fintype.card (City V) := by
    have h := Fintype.card_pos (α := V)
    simp only [City,Corner,Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  refine w.interpolate hc ha hu hn u c cs cz ct (w.priced ?_ ?_ u c cs cz ct)
  · rw [div_le_iff₀ (by linarith : (0:ℝ) < 4*k)]
    linarith
  intro p hp
  have hr : 8 * (((k : ℝ)+2) / (4*k)) / 3 = (2*(k : ℝ)+4) / (3*k) := by
    field_simp
    ring
  rw [hr]
  exact w.charged_walk hc hk hb p hp

/-- The only cut condition on this interval is 3-edge-connectivity. -/
theorem Wiring.three_eighths {a : ℝ} (ha : 3/8 ≤ a) (hu : a ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j l, c i l ≤ c i j + c j l) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point a) := by
  classical
  exact w.charged_four_thirds hc (le_refl 4) w.charges_four
    (le_trans (by norm_num) ha) hu u c cs cz ct

theorem Wiring.one_third [DecidableEq E] (hb : w.charges 6)
    {a : ℝ} (ha : 1/3 ≤ a) (hu : a ≤ 1/2)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j l, c i l ≤ c i j + c j l) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point a) :=
  w.charged_four_thirds hc (by decide) hb (le_trans (by norm_num) ha) hu u c cs cz ct

#print axioms Wiring.three_eighths
#print axioms Wiring.one_third

end Hexagon
