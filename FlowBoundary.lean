import FlowRank

/-!
# Pair the odd vertices of an edge set with binary labels

The value of the sum on the stars is the value of the sum on the edges.
-/

namespace RailBridge.Binary
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {g : E → V × V}

theorem star_boundary (d : E → ZMod 2) (u : V → ZMod 2) :
    (∑ v, (∑ e ∈ Paired.star g v, d e) * u v) = ∑ e, d e * diff g u e := by
  simp only [Paired.star, sum_filter, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [diff, CharTwo.sub_eq_add, Paired.edge_sum_star, mul_sum]
  apply sum_congr rfl
  intro v _
  split <;> simp

theorem star_value (d : E → ZMod 2) (v : V) :
    (∑ e, d e * diff g (fun w => if w = v then 1 else 0) e) =
    ∑ e ∈ Paired.star g v, d e := by
  rw [← star_boundary]
  simp

#print axioms star_boundary
#print axioms star_value
end RailBridge.Binary
