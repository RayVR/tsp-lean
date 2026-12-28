import SquareSwitch.Prescribe
import CycleTours
import TourHull

/-!
# A Hamiltonian decomposition of the half point

Each connected row is a single cycle. Exact half frequencies give a
tour mixture for all signed symmetric objectives.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

open FractionalCuts TSPRealTours
variable [Fintype V] [Nontrivial V] [Fintype I]

/-- No restriction on cuts missed by either fixed factor is needed. -/
theorem hamilton_tours (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h₆ : SixCuts g) (r : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (2*q) → List V,
      (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∑ j, pathCost c r (l j) r) = q * ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨q,hq',B,hc,hb⟩ := half_edges hg hq hn hl h₆
  choose l ht he using fun j =>
    cycle_tour hl (s.row (B j)) (hc j) (fun v => s.mixed_two (B j) v true) r
  refine ⟨q,hq',l,ht,fun c hs => ?_⟩
  simp_rw [fun j => he j c hs]
  have h (j) : (∑ e ∈ s.row (B j), c (g e).1 (g e).2) =
      ∑ e, if e ∈ s.row (B j) then c (g e).1 (g e).2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,sum_const,hb,nsmul_eq_mul]

/-- The half point is in the tour polytope itself. -/
theorem atom_hull (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hn : 4 ≤ Fintype.card V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h₆ : SixCuts g) (r : V) :
    graphPoint 4 g ∈ convexHull ℝ (TourHull.points r) := by
  apply TourHull.mem_convexHull (by omega) r (graphPoint_symm _ _)
  obtain ⟨q,hq',l,ht,he⟩ := hamilton_tours hg hq hn hl h₆ r
  intro c hs
  by_contra! hb
  have hne : (univ : Finset (Fin (2*q))).Nonempty := by
    rw [← card_pos,card_univ,Fintype.card_fin]
    omega
  have h := sum_lt_sum_of_nonempty hne (fun j _ => hb (l j) (ht j))
  rw [he c hs,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,graphPoint_cost 4 g c hs] at h
  push_cast at h
  linarith

#print axioms hamilton_tours
#print axioms atom_hull

end Switches

end
end RailBridge.SquareSwitch
