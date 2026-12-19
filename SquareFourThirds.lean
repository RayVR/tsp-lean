import SquareInitial
import SquareWalkLaw
import SquareExtremes
import WalkBarycenter
import MetricWalkBudget

/-!
# The four-thirds bound for all square points

The proof uses finite lists of connected even multigraphs on the initial support.
The lists from the extreme points combine at a common scale.
Euler circuits give tours for all metric cost tables at the same time.
-/

namespace SquareAxes

open Finset FractionalCuts RailBridge.Subdivision TSPRealTours

noncomputable section

variable {I V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}

theorem Paired.walk_budget (hp : Paired x) (hn : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  classical
  obtain ⟨K,_,w,h,ht⟩ := hp
  obtain ⟨a,ha,_⟩ := h.two_iff_series.mp ht
  obtain ⟨J,_,_,D,M,hw⟩ := h.noTriangles.initial_law hn a
  exact h.budget_of_law hn ha hw

variable [Fintype I]

theorem Point.walk_budget (h : Point v x) (hn : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  obtain ⟨Y,hp,he,_⟩ := h.dyadic
  haveI : Nonempty (Fin (2 ^ Fintype.card I)) := Fin.pos_iff_nonempty.mp (by positivity)
  exact walk_budget_of_average (M := Y) (by simpa using he)
    (fun j => (hp j).walk_budget hn)

theorem Point.exact_walks (h : Point v x) (hn : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin (3*k) → V → V → ℕ,
      (∀ j u w, f j u w = f j w u) ∧
      (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
      ∀ u w, ((∑ j, f j u w : ℕ) : ℝ) = 4 * k * x u w := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget hn
  refine ⟨k,hk,(walk_budget_iff_exact hk h.feasible ?_).mp hw⟩
  intro u w
  by_cases hu : 1 ≤ x u w
  · exact ⟨4*k,by rw [h.unit_value hn hu]; push_cast; ring⟩
  by_cases hz : x u w = 0
  · exact ⟨0,by simp [hz]⟩
  have hp := lt_of_le_of_ne (h.feasible.nonneg u w) (Ne.symm hz)
  have hh : x u w = 1/2 := by
    obtain ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h.support u w hp (lt_of_not_ge hu)
    · exact h.half i p
    rw [h.feasible.symm,h.half]
  exact ⟨2*k,by rw [hh]; push_cast; ring⟩

theorem Point.tours (h : Point v x) (hn : 3 ≤ Fintype.card V) (r : V) :
    ∃ k : ℕ, 0 < k ∧ EqualTours r x k := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget hn
  exact ⟨k,hk,hw.equalTours hn r hk⟩

theorem Point.four_thirds (h : Point v x) (hn : 3 ≤ Fintype.card V) (r : V)
    (c : V → V → ℝ) (hc : ∀ u w, c u w = c w u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u w z, c u z ≤ c u w + c w z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget hn
  exact hw.metric hn r hk c hc hz ht

#print axioms Point.walk_budget
#print axioms Point.exact_walks
#print axioms Point.tours
#print axioms Point.four_thirds

end
end SquareAxes
