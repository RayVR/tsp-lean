import MetricDetours
import OptimalFace

/-!
# Tours supported by input arms

A turn with two support arms joins cities with a common support neighbor.
The residual is a mixture of tours that use only support edges and these shortcuts.
-/

namespace FractionalCuts

open Finset TourHull

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A turn residual in the tour hull uses only input edges and shortcuts between
two positive input arms. -/
theorem residual_mem_support_tours {r : V} {x : V → V → ℝ} (hx : SubtourFeasible x)
    {t : ℝ} {T : V → V → V → ℝ}
    (hT : ∀ v a b, 0 ≤ T v a b)
    (hs : ∀ v a b, 0 < T v a b → 0 < x v a ∧ 0 < x v b)
    (hy : residual (fun i j ↦ t * x i j) T ∈ convexHull ℝ (points r)) :
    residual (fun i j ↦ t * x i j) T ∈
      convexHull ℝ {z | z ∈ points r ∧ ∀ i j, 0 < z i j →
        0 < x i j ∨ ∃ v, 0 < x v i ∧ 0 < x v j} := by
  let y := residual (fun i j ↦ t * x i j) T
  let supported := fun i j ↦ 0 < x i j ∨ ∃ v, 0 < x v i ∧ 0 < x v j
  let c := fun i j ↦ if supported i j then (0 : ℝ) else 1
  have hyfeas : SubtourFeasible y := hull_feasible hy
  have hturn_zero (i j : V) (hbad : ¬ supported i j) (v : V) : T v i j = 0 := by
    rcases (hT v i j).eq_or_lt with hzero | hpos
    · exact hzero.symm
    · exact False.elim (hbad (Or.inr ⟨v, hs v i j hpos⟩))
  have hjoined_zero (i j : V) (hbad : ¬ supported i j) : joined T i j = 0 := by
    unfold joined
    exact sum_eq_zero fun v _ ↦ hturn_zero i j hbad v
  have hy_zero (i j : V) (hbad : ¬ supported i j) : y i j = 0 := by
    have hxzero : x i j = 0 := by
      exact le_antisymm (not_lt.mp fun hpos ↦ hbad (Or.inl hpos)) (hx.nonneg i j)
    have hj := hjoined_zero i j hbad
    have hynonneg := hyfeas.nonneg i j
    change 0 ≤ residual (fun a b ↦ t * x a b) T i j at hynonneg
    rw [residual, hxzero, mul_zero, hj] at hynonneg
    change residual (fun a b ↦ t * x a b) T i j = 0
    rw [residual, hxzero, mul_zero, hj]
    linarith only [used_nonneg hT i j, used_nonneg hT j i, hynonneg]
  have hcy : objective c y = 0 := by
    unfold objective
    have hterm (i j : V) : c i j * y i j = 0 := by
      by_cases hsup : supported i j
      · simp [c, hsup]
      · rw [hy_zero i j hsup]
        simp
    simp_rw [hterm]
    simp
  have hlower (z : V → V → ℝ) (hz : z ∈ points r) : 0 ≤ objective c z := by
    apply objective_nonneg_of_entries hz.1
    intro i j
    by_cases hsup : supported i j <;> simp [c, hsup]
  obtain ⟨_, hface⟩ := mem_optimal_face hy c 0 hlower hcy.le
  apply convexHull_mono (s := {z | z ∈ points r ∧ objective c z = 0})
    (t := {z | z ∈ points r ∧ ∀ i j, 0 < z i j → supported i j})
  · rintro z ⟨hz, hcost⟩
    refine ⟨hz, ?_⟩
    intro i j hzij
    by_cases hsup : supported i j
    · exact hsup
    exfalso
    have hterm_nonneg (a b : V) : 0 ≤ c a b * z a b :=
      mul_nonneg (by
        by_cases hab : supported a b <;> simp [c, hab]) (hz.1.nonneg a b)
    have hsum : ∑ a, ∑ b, c a b * z a b = 0 := by
      unfold objective at hcost
      linarith
    have hrow := (sum_eq_zero_iff_of_nonneg (fun a _ ↦
      sum_nonneg fun b _ ↦ hterm_nonneg a b)).mp hsum i (mem_univ i)
    have hedge := (sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ hterm_nonneg i b)).mp hrow j (mem_univ j)
    simp [c, hsup] at hedge
    exact (ne_of_gt hzij) hedge
  · simpa [supported] using hface

#print axioms residual_mem_support_tours

end

end FractionalCuts
