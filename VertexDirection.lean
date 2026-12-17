import FractionalCuts
import CutObjectives
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Zero directions at vertices

Each vertex of the Held–Karp LP is unique on its tight equations.
A symmetric direction `y` is zero if `y` is zero on zero edges and tight cuts.
-/

namespace FractionalCuts

open Finset Filter Topology

private lemma eventually_add_mul_ge {a b c : ℝ} (h : c < a) :
    ∀ᶠ t : ℝ in 𝓝 0, c ≤ a + t * b := by
  have hcont : ContinuousAt (fun t : ℝ => a + t * b) 0 := by fun_prop
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, c < a + t * b :=
    hcont.eventually (eventually_gt_nhds (by simpa using h))
  exact hlt.mono fun _ ht => ht.le

/-- A symmetric direction `y` at a vertex `x` is zero if `y` is zero
on zero edges and tight cuts. -/
theorem direction_zero {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hmid : ∀ a b : V → V → ℝ, SubtourFeasible a → SubtourFeasible b →
      (∀ u v, a u v + b u v = 2 * x u v) → a = b)
    (y : V → V → ℝ)
    (hs : ∀ u v, y u v = y v u)
    (hz : ∀ u v, x u v = 0 → y u v = 0)
    (ht : ∀ S, IsTightCut x S → cutWeight y S = 0) : y = 0 := by
  by_cases hnt : Nontrivial V
  · have hdeg : ∀ v : V, cutWeight y {v} = 0 := by
      intro v
      obtain ⟨w, hw⟩ := exists_ne v
      exact ht {v} (isTightCut_singleton hx hw.symm)
    have hnonneg : ∀ᶠ t : ℝ in 𝓝 0, ∀ p : V × V, 0 ≤ x p.1 p.2 + t * y p.1 p.2 := by
      rw [Filter.eventually_all]
      intro ⟨u, v⟩
      rcases eq_or_lt_of_le (hx.nonneg u v) with h0 | hpos
      · exact Eventually.of_forall fun t => by simp [← h0, hz u v h0.symm]
      · exact eventually_add_mul_ge hpos
    have hsubtour : ∀ᶠ t : ℝ in 𝓝 0,
        ∀ U : Finset V, U.Nonempty → U ≠ univ →
          2 ≤ cutWeight (fun u v => x u v + t * y u v) U := by
      rw [Filter.eventually_all]
      intro U
      by_cases hU : U.Nonempty ∧ U ≠ univ
      · rcases eq_or_lt_of_le (hx.subtour U hU.1 hU.2) with h2 | hgt
        · have hyU : cutWeight y U = 0 := ht U ⟨hU.1, hU.2, h2.symm⟩
          exact Eventually.of_forall fun t _ _ => by
            rw [cutWeight_linear, ← h2, hyU]
            linarith
        · exact (eventually_add_mul_ge hgt).mono fun t hlt _ _ => by
            rw [cutWeight_linear]
            exact hlt
      · exact Eventually.of_forall fun _ hne huniv => False.elim (hU ⟨hne, huniv⟩)
    have hfeas : ∀ᶠ t : ℝ in 𝓝 0, SubtourFeasible (fun u v => x u v + t * y u v) := by
      filter_upwards [hnonneg, hsubtour] with t hnn hsub
      refine ⟨?_, ?_, ?_, ?_, hsub⟩
      · intro u v
        rw [hx.symm u v, hs u v]
      · intro v
        rw [hx.diag_zero v, hz v v (hx.diag_zero v)]
        ring
      · intro u v
        exact hnn (u, v)
      · intro v
        unfold degree
        rw [cutWeight_linear, hdeg v]
        have hd : cutWeight x {v} = 2 := hx.degree_two v
        linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hfeas
    let ε : ℝ := δ / 2
    have hεpos : 0 < ε := half_pos hδpos
    have hεlt : ε < δ := half_lt_self hδpos
    have hpos_feas : SubtourFeasible (fun u v => x u v + ε * y u v) := by
      refine hδ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
      exact hεlt
    have hneg_feas : SubtourFeasible (fun u v => x u v + (-ε) * y u v) := by
      refine hδ ?_
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hεpos]
      exact hεlt
    have heq : (fun u v => x u v + ε * y u v) = (fun u v => x u v + (-ε) * y u v) :=
      hmid _ _ hpos_feas hneg_feas (fun u v => by ring)
    funext u v
    have huv := congrFun (congrFun heq u) v
    have hmul : ε * y u v = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hεpos.ne'
  · haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    funext u v
    exact hz u v (by rw [Subsingleton.elim v u, hx.diag_zero])

#print axioms direction_zero

end FractionalCuts
