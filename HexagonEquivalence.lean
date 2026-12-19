import HexagonLift
import HexagonProjection
import CubicWalks
import SquareFourThirds

/-!
# The cubic graph and its expansion

At light weight 1/3, the expanded graph has a four-thirds walk budget
if and only if the cubic graph has one. The size of the list can change.
For a fixed metric, compare costs at 1/3 and 1/2 to cover the full interval.
-/

namespace Hexagon

open Finset RailBridge RailBridge.Subdivision FractionalCuts TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nontrivial V]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)

include hc

theorem Wiring.walk_iff :
    (∃ k : ℕ, 0 < k ∧ WalkBudget (w.point (1/3)) k) ↔
    ∃ k : ℕ, 0 < k ∧ WalkBudget (graphPoint 3 w.ends) k := by
  classical
  constructor
  · rintro ⟨k,hk,hw⟩
    exact ⟨k,hk,w.project hc hw⟩
  rintro ⟨k,hk,hw⟩
  obtain ⟨m,hm,hb⟩ := w.cubic_walks hc hw
  exact ⟨_, Nat.mul_pos (by decide) (Nat.mul_pos hk Fintype.card_pos), w.lift hc m hm hb⟩

omit [Nontrivial V] in
theorem Wiring.interpolate {a b : ℝ} (hba : b ≤ a) (ha : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card (City V)) (u : City V) (c : City V → City V → ℝ)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (h : ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point b)) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point a) := by
  classical
  by_cases hp : (∑ p, c p (heavy p)) ≤ ∑ p, c p (w.light p)
  · obtain ⟨l,hl,hcost⟩ := h
    refine ⟨l,hl,hcost.trans ?_⟩
    rw [Wiring.point,Wiring.point,FundamentalMatch.objective_table,FundamentalMatch.objective_table]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hp)]
  obtain ⟨l,hl,hcost⟩ := (w.half hc).four_thirds hn u c cs cz ct
  refine ⟨l,hl,hcost.trans ?_⟩
  rw [Wiring.point,Wiring.point,FundamentalMatch.objective_table,FundamentalMatch.objective_table]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (le_of_not_ge hp))]

theorem Wiring.from_cubic (hw : ∃ k : ℕ, 0 < k ∧ WalkBudget (graphPoint 3 w.ends) k)
    {a : ℝ} (ha : 1/3 ≤ a) (hu : a ≤ 1/2) (hn : 3 ≤ Fintype.card (City V))
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point a) := by
  obtain ⟨k,hk,hy⟩ := (w.walk_iff hc).mpr hw
  exact w.interpolate hc ha hu hn u c cs cz ct (hy.metric hn u hk c cs cz ct)

#print axioms Wiring.walk_iff
#print axioms Wiring.from_cubic

end Hexagon
