import PerturbedSingleLinkageLaws
import UltrametricOutsideCut

namespace PerturbedSingleLinkage
open TSPRealTours SelectedCutTours
variable {V : Type*}

/-- Propose a cut solely from observed threshold reachability, then certify it
using the bottleneck and observed cost inequalities. -/
noncomputable def observedSide (c : V → V → ℝ) (s : ℝ) (a : V) (v : V) : Bool :=
  @decide (Reach c s a v) (Classical.propDecidable _)

theorem observedSide_true (c : V → V → ℝ) (s : ℝ) (a v : V) :
    observedSide c s a v = true ↔ Reach c s a v := by simp [observedSide]

theorem planted_crosses_twice (u c : V → V → ℝ) (C : Set V) (a r : V)
    (ha : a ∈ C) (hr : r ∉ C) (h k η s : ℝ)
    (hl : h+η ≤ s) (hu : s < k)
    (hzero : ∀ a, u a a = 0) (hn : ∀ a b, 0 ≤ u a b)
    (htri : ∀ a b z, u a z ≤ max (u a b) (u b z))
    (herr : ∀ i j, u i j ≤ c i j ∧ c i j ≤ u i j+η)
    (hc : ∀ i j, c i j = c j i)
    (hin : ∀ i ∈ C, ∀ j ∈ C, u i j ≤ h)
    (hout : ∀ i ∈ C, ∀ j ∉ C, k ≤ u i j)
    (hgap : h+2*η < k)
    (tour : List V) (ht : IsTour r tour)
    (opt : ∀ l, IsTour r l → pathCost c r tour r ≤ pathCost c r l r) :
    crossing (observedSide c s a) r tour r = 2 := by
  let U := bottleneck c
  have cn (i j : V) := (hn i j).trans (herr i j).1
  have bnd (i j : V) := bottleneck_bounds u c η hzero hn htri herr i j
  have side (v : V) : observedSide c s a v = true ↔ v ∈ C :=
    (observedSide_true c s a v).trans (planted u c C a ha h k η s hl hu herr (hin a ha) hout v)
  have outside (v : V) (hv : observedSide c s a v = false) : v ∉ C := by
    intro hm
    have hh := (side v).mpr hm
    simp [hv] at hh
  obtain ⟨insideC,across,residual,margin⟩ := planted_margin u c C η h k hzero hn htri herr hin hout hgap
  refine UltrametricOutsideCut.every_optimum_crosses_twice c U hc
    (bottleneck_strong_triangle cn) (bottleneck_symm hc) (fun i j => (bnd i j).2.1)
    (observedSide c s a) r tour ht ?_ ⟨a,(side a).mpr ha⟩ k (h+η) η margin ?_ ?_ ?_ ?_ opt
  · cases hrb : observedSide c s a r
    · rfl
    · exact (hr ((side r).mp hrb)).elim
  · intro i j hi hj
    exact ((bnd i j).2.1.trans (insideC i ((side i).mp hi) j ((side j).mp hj))).trans (by linarith)
  · intro i j hi hj
    change k ≤ bottleneck c i j
    rw [bottleneck_symm hc i j]
    exact across j ((side j).mp hj) i (outside i hi)
  · intro i j hi hj _
    exact insideC i ((side i).mp hi) j ((side j).mp hj)
  · intro i j _ _ _
    exact residual i j

#print axioms planted_crosses_twice
end PerturbedSingleLinkage
