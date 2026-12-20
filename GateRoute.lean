import GateMetric

/-!
# A tour of the gate ring

Each gate block occurs in one interval.
Each rail occurs in order.
This gives two crossings of each cut with a positive tariff.
-/

namespace GateRing
open Finset RailBridge

open TSPRealTours

private def cellRoute (i : I) : List V :=
  [(i, 2), (i, 3), (i - 1, 6), (i - 1, 7),
    (i, 0), (i, 8), (i, 9), (i, 10), (i, 11), (i, 4),
    (i, 1), (i, 12), (i, 13), (i, 14), (i, 15), (i, 5)]

def route : List V :=
  (cellRoute 0 ++ cellRoute 1 ++ cellRoute 2).tail

theorem route_tour : IsTour ((0, 2) : V) route := by
  have h : (((0, 2) : V) :: route).Nodup := by decide +kernel
  have hu : (((0, 2) : V) :: route).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h]
    decide +kernel
  obtain ⟨hn, hd⟩ := List.nodup_cons.mp h
  refine ⟨hd, hn, fun v => ?_⟩
  exact List.mem_cons.mp (List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ v))

private def cost2 (u v : V) : ℕ :=
  2 * (if u = v then 0 else 1) + 9 * bill u v

theorem route_cost {c : V → V → ℝ}
    (hc : ∀ u v, c u v = (if u = v then 0 else 1) + (9 / 2 : ℝ) * bill u v) :
    pathCost c (0, 2) route (0, 2) = 1290 := by
  have hw : ∀ u v, 2 * c u v = (cost2 u v : ℝ) := by
    intro u v
    rw [hc u v]
    unfold cost2
    split_ifs <;> push_cast <;> ring
  apply (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [show (2 : ℝ) * 1290 = 2580 by norm_num]
  simp only [route, cellRoute, List.cons_append, List.nil_append, List.tail_cons,
    pathCost, mul_add, hw, ← Nat.cast_add]
  exact_mod_cast (by decide +kernel : _ = (2580 : ℕ))

#print axioms route_tour
#print axioms route_cost

end GateRing
