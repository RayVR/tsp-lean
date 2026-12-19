import HexagonConnected
import HexagonTotals
import HexagonFeasible
import HexagonCost
import ParallelLoads

/-!
# Expansion of a cubic walk distribution

Start with a list of walks with mean load at most 8/9 on each edge of the cubic graph.
The six-cycle construction then gives the four-thirds bound on the expanded graph.
-/

namespace Hexagon

open Finset RailBridge RailBridge.Subdivision
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nontrivial V]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)

include hc

theorem Wiring.lift {k : ℕ} (m : Fin (9*k) → E → ℕ) (hm : ∀ j, Walk w (m j))
    (hb : ∀ e, (∑ j, m j e) ≤ 8*k) :
    WalkBudget (w.point (1/3)) (3 * (k * Fintype.card (E → Bool))) := by
  classical
  obtain ⟨q,hq⟩ := total_counts w k (Fintype.card_fin _) m hm hb
  let n := k * Fintype.card (E → Bool)
  let s : Fin (3 * (3 * n)) ≃ Fin (9*k) × (E → Bool) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod,n]; ring)
  refine (walk_budget_iff_edge_loads (m := 3 * (3 * n))
    (w.feasible hc (1/3) (by norm_num) (by norm_num))
    w.link w.link_distinct (fun a => n * cap a) (w.cost n)).mpr ?_
  refine ⟨fun j => w.count (m (s j).1) (q (s j).1) (s j).2, ?_, ?_⟩
  · intro a
    have hs := Equiv.sum_comp s (fun t => w.count (m t.1) (q t.1) t.2 a)
    rw [Fintype.sum_prod_type] at hs
    exact hs.trans_le (hq a)
  intro j g hg
  exact (hm (s j).1).cut (q (s j).1) (s j).2 g hg

#print axioms Wiring.lift

end Hexagon
