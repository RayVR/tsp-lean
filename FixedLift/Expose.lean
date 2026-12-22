import SubtourDenominator

/-!
# A strict metric for each subtour vertex
-/

open scoped BigOperators

namespace FractionalCuts
open Finset Set CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each extreme subtour point is the unique optimum of a positive strict metric. -/
theorem exists_strict_metric_unique_optimum
    {x : V → V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y}) :
    ∃ c : V → V → ℝ,
      (∀ u, c u u = 0) ∧
      (∀ u v, c u v = c v u) ∧
      (∀ u v, u ≠ v → 0 < c u v) ∧
      (∀ u v w, u ≠ v → v ≠ w → c u w < c u v + c v w) ∧
      SubtourFeasible x ∧
      ∀ y, SubtourFeasible y →
        objective c x ≤ objective c y ∧ (objective c y = objective c x → y = x) := by
  classical
  have hxfeas : SubtourFeasible x := hx.1
  let Z : Finset (V × V) := univ.filter fun e ↦ e.1 ≠ e.2 ∧ x e.1 e.2 = 0
  let L : Finset (Finset V) := univ.filter fun S ↦ IsTightCut x S
  let base : V → V → ℝ := fun u v ↦
    (∑ e ∈ Z, edgeInd e.1 e.2 u v) + ∑ S ∈ L, delta S u v
  let M : ℝ := 1 + ∑ u : V, ∑ v : V, base u v
  let c : V → V → ℝ := fun u v ↦ if u = v then 0 else M + base u v
  have hbase_nonneg (u v : V) : 0 ≤ base u v := by
    apply add_nonneg
    · exact sum_nonneg fun e he ↦ by
        unfold edgeInd
        split_ifs <;> norm_num
    · exact sum_nonneg fun S hS ↦ delta_nonneg S u v
  have hbase_symm (u v : V) : base u v = base v u := by
    apply congrArg₂ (fun a b : ℝ ↦ a + b)
    · apply sum_congr rfl
      intro e he
      unfold edgeInd
      simp only [and_comm]
      ring
    · exact sum_congr rfl fun S _ ↦ delta_symm S u v
  have hbase_diag (u : V) : base u u = 0 := by
    have hzeroEdge : (∑ e ∈ Z, edgeInd e.1 e.2 u u) = 0 := by
      apply sum_eq_zero
      intro e he
      have hene : e.1 ≠ e.2 := (mem_filter.mp he).2.1
      have h₁ : ¬(u = e.1 ∧ u = e.2) := fun h ↦ hene (h.1.symm.trans h.2)
      have h₂ : ¬(u = e.2 ∧ u = e.1) := fun h ↦ hene (h.2.symm.trans h.1)
      simp [edgeInd, h₁, h₂]
    have hzeroCut : (∑ S ∈ L, delta S u u) = 0 := by
      apply sum_eq_zero
      intro S _
      simp [delta]
    dsimp [base]
    rw [hzeroEdge, hzeroCut, add_zero]
  have hMpos : 0 < M := by
    have hsum : 0 ≤ ∑ u : V, ∑ v : V, base u v :=
      sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hbase_nonneg u v
    dsimp [M]
    linarith
  have hbase_lt_M (u v : V) : base u v < M := by
    have hrow : base u v ≤ ∑ w : V, base u w :=
      single_le_sum (fun w _ ↦ hbase_nonneg u w) (mem_univ v)
    have hall : (∑ w : V, base u w) ≤ ∑ z : V, ∑ w : V, base z w :=
      single_le_sum (fun z _ ↦ sum_nonneg fun w _ ↦ hbase_nonneg z w) (mem_univ u)
    dsimp [M]
    linarith
  have hcdiag (u : V) : c u u = 0 := by simp [c]
  have hcsymm (u v : V) : c u v = c v u := by
    by_cases huv : u = v
    · subst v
      rfl
    · simp [c, huv, Ne.symm huv, hbase_symm]
  have hcpos (u v : V) (huv : u ≠ v) : 0 < c u v := by
    simp only [c, if_neg huv]
    exact add_pos_of_pos_of_nonneg hMpos (hbase_nonneg u v)
  have hctriangle (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) :
      c u w < c u v + c v w := by
    by_cases huw : u = w
    · subst w
      rw [hcdiag]
      exact add_pos (hcpos u v huv) (hcpos v u huv.symm)
    · simp only [c, if_neg huv, if_neg hvw, if_neg huw]
      have hub := hbase_lt_M u w
      have hnonneg := add_nonneg (hbase_nonneg u v) (hbase_nonneg v w)
      linarith
  have hbase_objective (y : V → V → ℝ) (hy : SubtourFeasible y) :
      objective base y =
        (∑ e ∈ Z, y e.1 e.2) + ∑ S ∈ L, cutWeight y S := by
    dsimp [base]
    rw [objective_add, objective_sum, objective_sum]
    simp_rw [objective_edge_value hy.symm, objective_delta hy.symm]
  have hc_objective (y : V → V → ℝ) (hy : SubtourFeasible y) :
      objective c y = M * Fintype.card V + objective base y := by
    have heq : objective c y = objective (fun u v ↦ M + base u v) y := by
      unfold objective
      congr 1
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases huv : u = v
      · subst v
        simp [c, hy.diag_zero]
      · simp [c, huv]
    rw [heq, objective_add]
    have hconst : objective (fun _ _ : V ↦ M) y = M * Fintype.card V := by
      unfold objective
      simp_rw [← mul_sum, hy.row_sum]
      simp
      ring
    rw [hconst]
  have hxZ : ∀ e ∈ Z, x e.1 e.2 = 0 := by
    intro e he
    exact (mem_filter.mp he).2.2
  have hxL : ∀ S ∈ L, cutWeight x S = 2 := by
    intro S hS
    exact (mem_filter.mp hS).2.2.2
  refine ⟨c, hcdiag, hcsymm, hcpos, hctriangle, hxfeas, ?_⟩
  intro y hy
  have hz_nonneg : 0 ≤ ∑ e ∈ Z, y e.1 e.2 :=
    sum_nonneg fun e _ ↦ hy.nonneg e.1 e.2
  have hcut_nonneg : 0 ≤ ∑ S ∈ L, (cutWeight y S - 2) := by
    apply sum_nonneg
    intro S hS
    have ht := (mem_filter.mp hS).2
    exact sub_nonneg.mpr (hy.subtour S ht.1 ht.2.1)
  have hxbase : objective base x = ∑ S ∈ L, (2 : ℝ) := by
    rw [hbase_objective x hxfeas]
    have hz : (∑ e ∈ Z, x e.1 e.2) = 0 := sum_eq_zero hxZ
    rw [hz, zero_add]
    exact sum_congr rfl hxL
  have hybase : objective base y =
      (∑ e ∈ Z, y e.1 e.2) + ∑ S ∈ L, cutWeight y S :=
    hbase_objective y hy
  have hbase_le : objective base x ≤ objective base y := by
    rw [hxbase, hybase]
    rw [show (∑ S ∈ L, cutWeight y S) =
        (∑ S ∈ L, (2 : ℝ)) + ∑ S ∈ L, (cutWeight y S - 2) by
      simp_rw [sum_sub_distrib]
      ring]
    linarith
  constructor
  · rw [hc_objective x hxfeas, hc_objective y hy]
    linarith
  · intro hcost
    have hbase_eq : objective base y = objective base x := by
      rw [hc_objective y hy, hc_objective x hxfeas] at hcost
      linarith
    have htotal :
        (∑ e ∈ Z, y e.1 e.2) + ∑ S ∈ L, (cutWeight y S - 2) = 0 := by
      rw [hybase, hxbase] at hbase_eq
      rw [show (∑ S ∈ L, cutWeight y S) =
          (∑ S ∈ L, (2 : ℝ)) + ∑ S ∈ L, (cutWeight y S - 2) by
        simp_rw [sum_sub_distrib]
        ring] at hbase_eq
      linarith
    have hzsum : (∑ e ∈ Z, y e.1 e.2) = 0 := by linarith
    have hcutsum : (∑ S ∈ L, (cutWeight y S - 2)) = 0 := by linarith
    have hyZ : ∀ e ∈ Z, y e.1 e.2 = 0 := by
      exact (sum_eq_zero_iff_of_nonneg fun e _ ↦ hy.nonneg e.1 e.2).mp hzsum
    have hyL : ∀ S ∈ L, cutWeight y S = 2 := by
      intro S hS
      have hall := (sum_eq_zero_iff_of_nonneg fun T hT ↦ by
        have ht := (mem_filter.mp hT).2
        exact sub_nonneg.mpr (hy.subtour T ht.1 ht.2.1)).mp hcutsum S hS
      linarith
    let d : V → V → ℝ := fun u v ↦ y u v - x u v
    have hdsymm (u v : V) : d u v = d v u := by
      dsimp [d]
      rw [hy.symm u v, hxfeas.symm u v]
    have hdzero (u v : V) (hzero : x u v = 0) : d u v = 0 := by
      by_cases huv : u = v
      · subst v
        simp [d, hy.diag_zero, hxfeas.diag_zero]
      · have huvZ : (u, v) ∈ Z := by simp [Z, huv, hzero]
        dsimp [d]
        rw [hyZ (u, v) huvZ, hzero]
        ring
    have hdtight (S : Finset V) (hS : IsTightCut x S) : cutWeight d S = 0 := by
      have hSL : S ∈ L := by simp [L, hS]
      rw [show cutWeight d S = cutWeight y S - cutWeight x S by
        unfold cutWeight crossWeight d
        simp_rw [sum_sub_distrib]]
      rw [hyL S hSL, hS.2.2]
      ring
    have hd := direction_zero hxfeas (extreme_midpoint_unique hx) d hdsymm hdzero hdtight
    funext u v
    have huv := congrFun (congrFun hd u) v
    dsimp [d] at huv
    linarith

#print axioms exists_strict_metric_unique_optimum

end
end FractionalCuts
