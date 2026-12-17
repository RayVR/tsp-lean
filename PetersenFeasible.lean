import Petersen

namespace Petersen

open Finset FractionalCuts

private def crossingEdges (S : Finset City) : ℕ :=
  ∑ u ∈ S, ((Sᶜ).filter fun v => adj u v = true).card

set_option maxRecDepth 100000 in
private theorem crossingEdges_three :
    ∀ S : Finset City, S.Nonempty → S ≠ univ → 3 ≤ crossingEdges S := by
  decide

private theorem cutWeight_eq (S : Finset City) :
    cutWeight point S = (2 / 3) * (crossingEdges S : ℝ) := by
  unfold cutWeight crossWeight point crossingEdges
  simp_rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  push_cast
  rw [← sum_mul]
  ring

private theorem point_degree (i : City) : degree point i = 2 := by
  rw [degree, cutWeight_eq]
  have hc : crossingEdges {i} = 3 := by
    unfold crossingEdges
    rw [sum_singleton]
    have hset : ((({i} : Finset City)ᶜ).filter fun v => adj i v = true) =
        (univ.filter fun v : City => adj i v = true) := by
      ext a
      simp only [mem_filter, mem_compl, mem_singleton, mem_univ, true_and]
      constructor
      · exact And.right
      · intro ha
        refine ⟨?_, ha⟩
        intro hai
        subst a
        rw [loopless] at ha
        contradiction
    rw [hset]
    exact cubic i
  rw [hc]
  norm_num

theorem feasible : SubtourFeasible point := by
  refine ⟨?_, ?_, ?_, point_degree, ?_⟩
  · intro u v
    unfold point
    rw [symm]
  · intro v
    simp [point, loopless]
  · intro u v
    unfold point
    split <;> norm_num
  · intro S hS hproper
    rw [cutWeight_eq]
    have hc := crossingEdges_three S hS hproper
    have hc_real : (3 : ℝ) ≤ crossingEdges S := by exact_mod_cast hc
    nlinarith

#print axioms feasible

end Petersen
