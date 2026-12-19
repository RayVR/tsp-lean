import HexagonCost
import HexagonTour
import HexagonSelect

/-!
# Metric tours from the cost bound on a cubic graph

Use the sum of the two light costs as the price of the related edge of the cubic graph.
If the light weight is at most 7/16, the local bound of 3/4 meets the heavy edge limit.
-/

namespace Hexagon

open Finset TSPRealTours FractionalCuts

/-- A priced walk gives a metric tour with cost not more than `4/3` of the point objective. -/
theorem Wiring.priced {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (w : Wiring V E) {a : ℝ} (hu : a ≤ 7/16)
    (hw : ∀ p : E → ℝ, (∀ e, 0 ≤ p e) → ∃ m : E → ℕ, Walk w m ∧
      (∀ v, pair (m ∘ w.edge v) ≠ none) ∧
      (∑ e, (m e : ℝ) * p e) ≤ (8*a/3) * ∑ e, p e)
    (u : City V) (c : City V → City V → ℝ) (cs : ∀ i j, c i j = c j i)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour u l ∧ pathCost c u l u ≤ 4/3 * objective c (w.point a) := by
  have hc : ∀ i j, 0 ≤ c i j := fun i j => by
    have h := ct i j i
    rw [cz i, cs j i] at h
    linarith
  let d : Label V E → ℝ := fun t => c (w.link t).1 (w.link t).2
  let p : E → ℝ := fun e => ∑ b, d (.inr (.inr (e, b)))
  have hd : ∀ t, 0 ≤ d t := fun t => hc _ _
  have hp : ∀ e, 0 ≤ p e := fun e => sum_nonneg fun b _ => hd _
  obtain ⟨m, hm, hpair, hprice⟩ := hw p hp
  obtain ⟨r, hsel⟩ := hm.select hpair d hd
  obtain ⟨l, hl, htour⟩ := hm.tour (fun _ => none) r u
  refine ⟨l, hl, ?_⟩
  have hU : 0 ≤ ∑ t, d (.inl t) := sum_nonneg fun t _ => hd _
  have hH : 0 ≤ ∑ t, d (.inr (.inl t)) := sum_nonneg fun t _ => hd _
  have hunit : (5/4 : ℝ) * (∑ t, d (.inl t)) ≤ (4/3 : ℝ) * (∑ t, d (.inl t)) :=
    mul_le_mul_of_nonneg_right (by norm_num) hU
  have hheavy : (3/4 : ℝ) * (∑ t, d (.inr (.inl t))) ≤
      (4/3 : ℝ) * (1 - a) * (∑ t, d (.inr (.inl t))) :=
    mul_le_mul_of_nonneg_right (by linarith) hH
  have hcost : pathCost c u l u ≤ ∑ t, (w.count m (fun _ => none) r t : ℝ) * d t :=
    htour c cs cz ct
  have hobj : objective c (w.point a) =
      (∑ t, d (.inl t)) + (1 - a) * (∑ t, d (.inr (.inl t))) + a * ∑ e, p e :=
    w.objective_point a c cs
  linarith

#print axioms Wiring.priced

end Hexagon
