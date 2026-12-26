import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Real.Basic

/-!
# A minimum cost assignment for a fixed price table

After the choice of labels the price of each arc is fixed.
The Birkhoff theorem gives a permutation at no additional cost.
-/

namespace RailBridge.Layers
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem perm_cost (c : V → V → ℝ) (σ : Equiv.Perm V) :
    ∑ i, ∑ j, σ.permMatrix ℝ i j * c i j = ∑ i, c i (σ i) := by
  apply sum_congr rfl
  intro i _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, ite_mul]

/-- Rounding preserves an upper bound on the cost for one price table. -/
theorem perm_le_fractional (c : V → V → ℝ) {M : Matrix V V ℝ}
    (hm : M ∈ doublyStochastic ℝ V) :
    ∃ σ : Equiv.Perm V, (∑ i, c i (σ i)) ≤ ∑ i, ∑ j, M i j * c i j := by
  obtain ⟨σ,_,hmin⟩ := exists_min_image univ (fun σ : Equiv.Perm V => ∑ i, c i (σ i))
    univ_nonempty
  obtain ⟨w,hw,hs,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  refine ⟨σ,?_⟩
  calc
    _ = ∑ τ, w τ * ∑ i, c i (σ i) := by rw [← sum_mul,hs,one_mul]
    _ ≤ ∑ τ, w τ * ∑ i, c i (τ i) :=
      sum_le_sum fun τ ht => mul_le_mul_of_nonneg_left (hmin _ ht) (hw τ)
    _ = _ := by
      rw [← he]
      simp_rw [← perm_cost c, mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul,
        mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm

#print axioms perm_le_fractional

end
end RailBridge.Layers
