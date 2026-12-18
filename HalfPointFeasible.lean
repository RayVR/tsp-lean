import OrientedTurn

/-!
# Cuts of half-integral points with a unit matching

A union of matching pairs needs four crossing edges of the permutation.
The permutation can have more than one cycle.
-/

namespace FundamentalMatch
open Finset FractionalCuts
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The cut criterion also applies when the permutation has more than one cycle. -/
theorem halfPoint_feasible_iff {M : W → W} (hM : IsMatching M)
    (F : Equiv.Perm W) (hd : ∀ v, F v ≠ v) :
    SubtourFeasible (halfPoint M F) ↔
      ∀ S : Finset W, S.Nonempty → S ≠ univ → (∀ v, M v ∈ S ↔ v ∈ S) →
        4 ≤ cutWeight (fun i j => (permEdge F i j : ℝ)) S := by
  have hz (v : W) : F.permMatrix ℝ v v = 0 := by simp [Equiv.toPEquiv_apply,hd v]
  have hr (i : W) : (∑ j, (permEdge F i j : ℝ)) = 2 := by
    rw [← Nat.cast_sum,sum_permEdge_row]
    norm_num
  have he (i j : W) : (permEdge F i j : ℝ) = F.permMatrix ℝ i j + F.permMatrix ℝ j i := by
    simp [permEdge,Equiv.toPEquiv_apply]
  have hi (S : Finset W) : crossWeight (fun i j => (permEdge F i j : ℝ)) S S =
      2 * crossWeight (F.permMatrix ℝ) S S := by
    simp only [crossWeight,he,sum_add_distrib,two_mul]
    rw [sum_comm (s := S) (t := S) (f := fun i j => F.permMatrix ℝ j i)]
  rw [halfPoint_eq,pairPoint_feasible_iff hM permMatrix_mem_doublyStochastic hz]
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  rw [cutWeight_eq_two_mul_card_sub hr, hi]
  constructor <;> intro h <;> linarith

#print axioms halfPoint_feasible_iff

end
end FundamentalMatch
