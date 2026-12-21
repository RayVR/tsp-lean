import EvenComponents
import WeightedTourBudget

/-!
# Edge weight matrix on a shore

This file makes a symmetric matrix from edge weights with `edgeInd`.
The matrix keeps the weight of each cut and the value of each symmetric objective.
On a shore `Q` with zero internal weight, each vertex row has sum `4`.
-/

namespace RailBridge.Uniform
open Finset FractionalCuts

/-- A weighted sum of `edgeInd` gives a symmetric matrix on `V`.
The matrix has zero values on `Q` and row sum `4` at each vertex in `Q`.
It keeps each cut weight on `border g` and each symmetric objective value. -/
theorem shore_weight {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2) (Q : Finset V)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hq : ∀ v ∈ Q, (∑ e ∈ border g {v}, a e) = 4)
    (hi : ∀ e, (g e).1 ∈ Q → (g e).2 ∈ Q → a e = 0) :
    ∃ z : V → V → ℝ, (∀ u v, z u v = z v u) ∧ (∀ u, z u u = 0) ∧
      (∀ u v, 0 ≤ z u v) ∧ (∀ v ∈ Q, (∑ j, z v j) = 4) ∧
      (∀ i ∈ Q, ∀ j ∈ Q, z i j = 0) ∧
      (∀ U, cutWeight z U = ∑ e ∈ border g U, a e) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        objective c z = ∑ e, a e * c (g e).1 (g e).2 := by
  let z : V → V → ℝ := fun u v => ∑ e, a e * edgeInd (g e).1 (g e).2 u v
  have hzs (u v : V) : z u v = z v u :=
    sum_congr rfl fun e _ => by rw [edgeInd_symm]
  have hzd (u : V) : z u u = 0 :=
    sum_eq_zero fun e _ => by rw [edgeInd_diag_zero (hl e) u, mul_zero]
  have hzp (u v : V) : 0 ≤ z u v :=
    sum_nonneg fun e _ => mul_nonneg (ha e) (edgeInd_nonneg _ _ _ _)
  have hobj (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) :
      objective c z = ∑ e, a e * c (g e).1 (g e).2 := by
    rw [CutObjectives.objective_comm, CutObjectives.objective_sum c univ
      (fun e u v => a e * edgeInd (g e).1 (g e).2 u v)]
    exact sum_congr rfl fun e _ => by
      rw [CutObjectives.objective_mul c (edgeInd (g e).1 (g e).2),
        CutObjectives.objective_edge_value hc]
  have hcut (U : Finset V) : cutWeight z U = ∑ e ∈ border g U, a e := by
    rw [← CutObjectives.objective_delta hzs U, hobj _ (CutObjectives.delta_symm U),
      border, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;>
      simp [CutObjectives.delta, h1, h2]
  have hrow (v : V) (hv : v ∈ Q) : (∑ j, z v j) = 4 := by
    have hs := hcut {v}
    simp only [cutWeight, crossWeight, sum_singleton] at hs
    rw [← sum_add_sum_compl {v}, sum_singleton, hzd v, zero_add, hs, hq v hv]
  have hzero (i : V) (hiQ : i ∈ Q) (j : V) (hjQ : j ∈ Q) : z i j = 0 := by
    refine sum_eq_zero fun e _ => ?_
    by_cases hQ : (g e).1 ∈ Q ∧ (g e).2 ∈ Q
    · rw [hi e hQ.1 hQ.2, zero_mul]
    · have h0 : edgeInd (g e).1 (g e).2 i j = 0 := by
        unfold edgeInd
        have hn1 : ¬ (i = (g e).1 ∧ j = (g e).2) := by
          rintro ⟨rfl, rfl⟩; exact hQ ⟨hiQ, hjQ⟩
        have hn2 : ¬ (i = (g e).2 ∧ j = (g e).1) := by
          rintro ⟨rfl, rfl⟩; exact hQ ⟨hjQ, hiQ⟩
        simp [hn1, hn2]
      rw [h0, mul_zero]
  exact ⟨z, hzs, hzd, hzp, hrow, hzero, hcut, hobj⟩

#print axioms shore_weight

end RailBridge.Uniform
