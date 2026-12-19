import HexagonReduction
import CubicSlots
import WalkPeriods

/-!
# Walks on a cubic graph

Three copies of a walk budget give `9 * k` walks with maximum total load `8 * k` on each edge.
Each connected even multigraph contains a walk with equal or lower multiplicities.
-/

namespace Hexagon

open Finset RailBridge RailBridge.Subdivision

/-- Three copies of a walk budget on a 3-edge-connected cubic graph give
`9 * k` walks with maximum total load `8 * k` on each edge. -/
theorem Wiring.cubic_walks {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (hw : WalkBudget (graphPoint 3 w.ends) k) :
    ∃ m : Fin (9*k) → E → ℕ, (∀ j, Walk w (m j)) ∧ ∀ e, (∑ j, m j e) ≤ 8*k := by
  have h3 : WalkPacking (graphPoint 3 w.ends) (9 * k) (12 * (k : ℝ)) := by
    have h := WalkPacking.add (WalkPacking.add hw hw) hw
    have hm : 3 * k + 3 * k + 3 * k = 9 * k := by omega
    have hC : (4 : ℝ) * k + 4 * k + 4 * k = 12 * k := by ring
    rwa [hm, hC] at h
  have hx : FractionalCuts.SubtourFeasible (graphPoint 3 w.ends) :=
    graphPoint_feasible 3 (by decide) w.ends w.distinct w.regular hc
  have hcost : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (12 * (k : ℝ)) * FractionalCuts.objective c (graphPoint 3 w.ends) =
        ∑ e, ((8 * k : ℕ) : ℝ) * c (w.ends e).1 (w.ends e).2 := by
    intro c hsym
    rw [graphPoint_cost 3 w.ends c hsym, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    push_cast
    ring
  obtain ⟨a, ha, hcut⟩ :=
    (walk_budget_iff_edge_loads hx w.ends w.distinct (fun _ => 8 * k) hcost).mp h3
  have hconn : ∀ j (g : V → Bool),
      (∀ e, 0 < a j e → g (w.ends e).1 = g (w.ends e).2) → ∀ v u, g v = g u := by
    intro j g hg v u
    by_contra hne
    have h2 := (hcut j g ⟨v, u, hne⟩).1
    have hzero : (∑ e, if g (w.ends e).1 ≠ g (w.ends e).2 then a j e else 0) = 0 := by
      refine sum_eq_zero fun e _ => ?_
      split_ifs with hdiff
      · by_contra hnz
        exact hdiff (hg e (Nat.pos_of_ne_zero hnz))
      · rfl
    omega
  have heven : ∀ j v, Even (∑ i, a j (w.edge v i)) := by
    intro j v
    let z : V → Bool := fun u => decide (u = v)
    have hnc : PathSubtour.Nonconstant z := by
      have hd := w.distinct (w.edge v 0)
      by_cases h1 : (w.ends (w.edge v 0)).1 = v
      · have h2 : (w.ends (w.edge v 0)).2 ≠ v := fun h => hd (h1.trans h.symm)
        exact ⟨v, (w.ends (w.edge v 0)).2, by simp [z, h2]⟩
      · exact ⟨v, (w.ends (w.edge v 0)).1, by simp [z, h1]⟩
    have hsum : (∑ i, a j (w.edge v i)) =
        ∑ e, if z (w.ends e).1 ≠ z (w.ends e).2 then a j e else 0 := by
      have hs := w.slot_sum (fun u i => if u = v then a j (w.edge u i) else 0)
      have hlhs : (∑ u, ∑ i, if u = v then a j (w.edge u i) else 0) = ∑ i, a j (w.edge v i) := by
        rw [Fintype.sum_eq_single v]
        · simp
        · intro u huv
          simp [huv]
      rw [← hlhs, hs]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_bool]
      simp only [w.port_edge]
      have hd := w.distinct e
      change (if (w.ends e).2 = v then a j e else 0) +
          (if (w.ends e).1 = v then a j e else 0) =
        if decide ((w.ends e).1 = v) ≠ decide ((w.ends e).2 = v) then a j e else 0
      by_cases h1 : (w.ends e).1 = v <;> by_cases h2 : (w.ends e).2 = v
      · exact (hd (h1.trans h2.symm)).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsum]
    exact (hcut j z hnc).2
  choose m hm hle _ using fun j => reduce_walk w (a j) (hconn j) (heven j)
  refine ⟨m, hm, fun e => (sum_le_sum fun j _ => hle j e).trans (ha e)⟩

#print axioms Wiring.cubic_walks

end Hexagon
