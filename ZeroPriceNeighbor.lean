import CutObjectives

/-!
# A zero-price neighbor

A symmetric objective below two has a zero-price positive edge at each vertex.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cost on edges incident to one vertex is at most the full symmetric objective. -/
theorem incident_cost_le_objective {y : V → V → ℝ} (hy : SubtourFeasible y)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i) (i : V) :
    (∑ j, (f i j : ℝ) * y i j) ≤ objective (fun a b => (f a b : ℝ)) y := by
  let g : V → V → ℝ := fun a b => (f a b : ℝ) * y a b
  have hg (a b : V) : 0 ≤ g a b :=
    mul_nonneg (Nat.cast_nonneg _) (hy.nonneg _ _)
  have hgsymm (a b : V) : g a b = g b a := by
    dsimp [g]
    rw [hf, hy.symm]
  have hgii : g i i = 0 := by simp [g, hy.diag_zero]
  have hrow : (∑ j, g i j) = ∑ j ∈ univ.erase i, g j i := by
    rw [← sum_erase_add _ _ (mem_univ i), hgii, add_zero]
    exact sum_congr rfl fun j hj => hgsymm i j
  have hrest : (∑ j, g i j) ≤ ∑ a ∈ univ.erase i, ∑ b, g a b := by
    rw [hrow]
    exact sum_le_sum fun a _ => single_le_sum (fun b _ => hg a b) (mem_univ i)
  have htotal : 2 * (∑ j, g i j) ≤ ∑ a, ∑ b, g a b := by
    have htotal_eq : (∑ a, ∑ b, g a b) =
        (∑ a ∈ univ.erase i, ∑ b, g a b) + ∑ b, g i b := by
      rw [sum_erase_add _ _ (mem_univ i)]
    rw [htotal_eq]
    linarith
  change (∑ j, g i j) ≤ (1 / 2 : ℝ) * ∑ a, ∑ b, g a b
  linarith

/-- Every vertex has a positive incident edge with natural price zero. -/
theorem zero_price_neighbor {y : V → V → ℝ} (hy : SubtourFeasible y)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (hcost : objective (fun i j => (f i j : ℝ)) y < 2) :
    ∀ i, ∃ j, j ≠ i ∧ 0 < y i j ∧ f i j = 0 := by
  intro i
  by_contra h
  push_neg at h
  have hterm (j : V) : y i j ≤ (f i j : ℝ) * y i j := by
    by_cases hji : j = i
    · subst j
      simp [hy.diag_zero]
    by_cases hyij : y i j = 0
    · simp [hyij]
    have hypos : 0 < y i j := lt_of_le_of_ne (hy.nonneg i j) (Ne.symm hyij)
    have hfpos : 1 ≤ f i j := by
      have hfne : f i j ≠ 0 := h j hji hypos
      omega
    have hfpos' : (1 : ℝ) ≤ f i j := by exact_mod_cast hfpos
    nlinarith
  have hrow := hy.row_sum i
  have hincident := incident_cost_le_objective hy f hf i
  have hsum : (∑ j, y i j) ≤ ∑ j, (f i j : ℝ) * y i j :=
    sum_le_sum fun j _ => hterm j
  linarith

#print axioms incident_cost_le_objective
#print axioms zero_price_neighbor

end

end HalfCuts
