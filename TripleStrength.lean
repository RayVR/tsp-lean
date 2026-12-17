import TripleProjection
import MajorityMass
import JointStrength

/-!
# Cut strength of a symmetric triple projection

The absolute deviation of the majority mass gives a lower bound on
each cut with two or more vertices on each side. The symmetry
also permits a second application of all oriented bounds.
-/

namespace FractionalCuts.TripleWeights
open Finset HalfCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ} (hu : TripleWeights U)
include hu

theorem cut_slack (S : Finset V) (hs : large S) :
    1/3 ≤ slack (used U) S := by
  have h := major_deviation hu S hs
  linarith [abs_nonneg (payment U (major S)/2 - (S.card : ℝ))]

theorem feasible : SubtourFeasible (used U) := by
  have hd (v : V) : FractionalCuts.degree (used U) v = 2 := by
    rw [← hu.degree v]
    simp only [FractionalCuts.degree,cutWeight,crossWeight,sum_singleton]
    rw [← add_sum_erase univ (used U v) (mem_univ v),hu.diagonal,zero_add]
    congr 1
    ext b
    simp [eq_comm]
  refine ⟨hu.symmetric,hu.diagonal,fun a b => sum_nonneg (fun d _ => hu.nonneg a b d),hd,?_⟩
  have hsmall (S : Finset V) (hs : S.Nonempty) (hc : ¬ 2 ≤ S.card) :
      2 ≤ cutWeight (used U) S := by
    have := card_pos.mpr hs
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact (hd v).ge
  intro S hs ht
  by_cases ha : 2 ≤ S.card
  · by_cases hb : 2 ≤ Sᶜ.card
    · have h := hu.cut_slack S ⟨ha,hb⟩
      unfold slack at h
      linarith
    rw [← cutWeight_compl hu.symmetric]
    exact hsmall _ (nonempty_iff_ne_empty.mpr (by simpa using ht)) hb
  exact hsmall _ hs ha

theorem bounds : FullTurns (used U) U ∧ ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
    oneLoss U S ≤ 2 * (cutWeight (used U) S - 2) := by
  apply hu.paired.loss_bounds hu.feasible
  intro S hS
  obtain ⟨hs,ht⟩ := (mem_filter.mp hS).2
  exact sub_nonpos.mpr (hu.sparse S hs ht)

theorem amplify {I : Type} [Fintype I] {S : I → Finset V}
    {w : I → ℝ} {C d : V → V → ℝ} (h : OrientedBound S w C d) :
    (1+1/3)*(∑ i, w i) ≤ objective d (used U) := by
  have hb := h.mix_lower hu.feasible hu.bounds.1 hu.bounds.2
    (by norm_num : (0:ℝ) ≤ 1/3) le_rfl
  rw [hu.fixed] at hb
  exact hb

/-- Each triple projection satisfies graph inequalities from three groups. -/
theorem graphs {m : ℕ} (hm : 3 ≤ m) : GraphTours.Strengthened m (used U) := by
  refine GraphTours.of_interpolation hm ?_ le_rfl hu.feasible hu.feasible ?_
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  · intro I _ S w C d h
    linarith only [hu.amplify h]

theorem joint : JointFeasible 3 (used U) := by
  refine ⟨trees_of_oriented (by norm_num : (1:ℝ)/7 ≤ 1/3) hu.feasible hu.amplify,
    paths_of_oriented le_rfl hu.feasible ?_,
    Crown.of_oriented le_rfl hu.feasible (r := 1/3) (by rw [Crown.rate_two]; norm_num)
      hu.amplify,hu.graphs (by decide)⟩
  intro I _ S w C d h
  simpa using hu.amplify h

#print axioms feasible
#print axioms amplify
#print axioms graphs
#print axioms joint
end
end FractionalCuts.TripleWeights
