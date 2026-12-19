import SquareAuxCut
import OddMatching

/-!
# The fractional perfect matching on square rows and triangles

In the degree two convention, each copy has weight one third.
A selected edge in a perfect matching has weight two.
-/

namespace SquareAxes

open Finset RailBridge FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) [DecidableEq I] [DecidableEq T]

theorem aux_thirds_point : OddMatching.Point (graphPoint 6 (auxEnds h hn a)) := by
  refine ⟨graphPoint_symm _ _,graphPoint_diag _ _ (auxEnds_loopless h hn a),
    graphPoint_nonneg _ _,?_,?_⟩
  · intro z
    have hr := auxEnds_regular h hn a (fun u => if z = u then 1 else 0)
    simp only [sum_ite_eq,mem_univ,↓reduceIte,mul_one] at hr
    unfold graphPoint
    rw [← mul_sum,sum_comm]
    simp_rw [sum_edgeInd]
    have hr' := congrArg Nat.cast (α := ℕ) (β := ℝ) hr
    push_cast at hr'
    rw [hr']
    norm_num
  intro S hs
  let f (z : Aux v t) := decide (z ∈ S)
  have hm : (∑ z, bit (f z)) = S.card := by simp [f,bit]
  have hb := six_of_odd h hn a f (hm.symm ▸ hs)
  rw [graphPoint_cut]
  change 2 ≤ 2 / ((6 : ℕ) : ℝ) * (RailBridge.boundary (auxEnds h hn a) f : ℝ)
  have hb' : (6 : ℝ) ≤ RailBridge.boundary (auxEnds h hn a) f := by exact_mod_cast hb
  push_cast
  linarith

#print axioms aux_thirds_point

end
end SquareAxes
