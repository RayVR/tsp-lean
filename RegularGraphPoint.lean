import GraphBoundary
import CutObjectives

/-!
# Subtour points from regular multigraphs

Give each edge weight 2/k. The metric objective and the cut values
come from sums over the edge copies.
-/

namespace RailBridge

open Finset FractionalCuts CutObjectives

noncomputable section

/-- The scaled edge table of a regular multigraph. -/
def graphPoint {V E : Type} [Fintype E] [DecidableEq V]
    (k : ℕ) (g : E → V × V) (i j : V) : ℝ :=
  (2 / (k : ℝ)) * ∑ e, edgeInd (g e).1 (g e).2 i j

private theorem graphPoint_symm {V E : Type} [Fintype E] [DecidableEq V]
    (k : ℕ) (g : E → V × V) (i j : V) :
    graphPoint k g i j = graphPoint k g j i := by
  unfold graphPoint
  congr 1
  apply sum_congr rfl
  intro e _
  exact edgeInd_symm _ _ _ _

private theorem graphPoint_diag {V E : Type} [Fintype E] [DecidableEq V]
    (k : ℕ) (g : E → V × V) (hloop : ∀ e, (g e).1 ≠ (g e).2) (i : V) :
    graphPoint k g i i = 0 := by
  unfold graphPoint
  rw [Finset.sum_eq_zero]
  · ring
  · intro e _
    exact edgeInd_diag_zero (hloop e) i

private theorem graphPoint_nonneg {V E : Type} [Fintype E] [DecidableEq V]
    (k : ℕ) (g : E → V × V) (i j : V) :
    0 ≤ graphPoint k g i j := by
  unfold graphPoint
  apply mul_nonneg
  · exact div_nonneg (by norm_num) (Nat.cast_nonneg k)
  · exact sum_nonneg fun e _ ↦ edgeInd_nonneg _ _ _ _

/-- The objective for a symmetric cost is the scaled sum of the edge costs. -/
theorem graphPoint_cost {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] (k : ℕ) (g : E → V × V)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) :
    objective c (graphPoint k g) =
      (2 / (k : ℝ)) * ∑ e, c (g e).1 (g e).2 := by
  rw [CutObjectives.objective_comm]
  change objective (fun a b ↦ (2 / (k : ℝ)) *
    ∑ e, edgeInd (g e).1 (g e).2 a b) c = _
  simp_rw [Finset.mul_sum]
  rw [CutObjectives.objective_sum]
  simp_rw [CutObjectives.objective_mul, CutObjectives.objective_comm,
    objective_edgeInd hc]

theorem graphPoint_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (k : ℕ) (g : E → V × V) (S : Finset V) :
    cutWeight (graphPoint k g) S =
      (2 / (k : ℝ)) * boundary g (fun i => decide (i ∈ S)) := by
  rw [← objective_delta (graphPoint_symm k g), graphPoint_cost _ _ _ (delta_symm S)]
  unfold boundary
  rw [Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  unfold delta jump
  split_ifs <;> simp_all

/-- The scaled edge table is subtour feasible. -/
theorem graphPoint_feasible {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] (k : ℕ) (hk : 0 < k) (g : E → V × V)
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hregular : ∀ f : V → ℕ,
      (∑ e, (f (g e).1 + f (g e).2)) = k * ∑ v, f v)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → k ≤ boundary g f) :
    SubtourFeasible (graphPoint k g) := by
  refine ⟨graphPoint_symm k g, graphPoint_diag k g hloop,
    graphPoint_nonneg k g, ?_, ?_⟩
  · intro v
    unfold degree
    rw [graphPoint_cut]
    have hb : boundary g (fun i ↦ decide (i ∈ ({v} : Finset V))) = k := by
      let f : V → ℕ := fun i ↦ if i = v then 1 else 0
      have hr := hregular f
      have hsum : ∑ i, f i = 1 := by simp [f]
      rw [hsum, mul_one] at hr
      rw [← hr]
      apply sum_congr rfl
      intro e _
      unfold jump f
      rcases hge : g e with ⟨a, b⟩
      have hab : a ≠ b := by simpa [hge] using hloop e
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [hge, ha, hb]
      exact (hab (ha.trans hb.symm)).elim
    rw [hb]
    field_simp
  · intro U hU hUne
    rw [graphPoint_cut]
    have hnc : PathSubtour.Nonconstant (fun i ↦ decide (i ∈ U)) := by
      obtain ⟨a, ha⟩ := hU
      have hUc : Uᶜ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hUne
        rw [← compl_compl U, hempty, compl_empty]
      obtain ⟨b, hb⟩ := hUc
      exact ⟨a, b, by simp [ha, Finset.mem_compl.mp hb]⟩
    have hb := hcut (fun i ↦ decide (i ∈ U)) hnc
    have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
    norm_cast at hb
    apply (show (2 : ℝ) = (2 / (k : ℝ)) * k by field_simp).le.trans
    gcongr

#print axioms graphPoint_feasible
#print axioms graphPoint_cost

end
end RailBridge
