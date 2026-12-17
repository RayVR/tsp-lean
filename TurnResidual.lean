import TurnWeights

/-!
# The residual graph of a partial set of shortcuts

A retained vertex keeps its degree. Each edge at a center loses only the weight
of pairs at that center.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {R : Finset V} {T : V → V → V → ℝ}

namespace PartialTurns
variable (h : PartialTurns x R T)
include h

theorem retained (v : V) (hv : v ∈ R) (a : V) : used T v a = 0 := by
  exact le_antisymm (by simpa only [if_pos hv] using h.cap v a) (used_nonneg h.nonneg v a)

theorem zero_of_used {v a : V} (hz : used T v a = 0) (b : V) : T v a b = 0 := by
  exact le_antisymm ((single_le_sum (f := fun u => T v a u)
    (fun u _ => h.nonneg v a u) (mem_univ b)).trans hz.le) (h.nonneg v a b)

theorem degree_kept (hx : SubtourFeasible x) (a : V) (ha : a ∈ R) :
    degree (residual x T) a = 2 := by
  have hz : loss T {a} = 0 := by
    refine sum_eq_zero fun v _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    by_cases hv : v = a
    · subst v
      rw [h.zero_of_used (h.retained _ ha _) _,mul_zero]
    by_cases hb : b = a
    · subst b
      by_cases hc : c = a
      · subst c; rw [h.diag,mul_zero]
      · simp [turn,hv,hc]
    · simp [turn,hv,hb]
  rw [degree,cut_residual hx.symm h.symm,hz,sub_zero]
  exact hx.degree_two a

variable (hc : ∀ u ∉ R, ∀ v ∉ R, x u v = 0)
include hc

theorem unused_center (a : V) (ha : a ∉ R) (v : V) : used T v a = 0 := by
  by_cases hv : v ∈ R
  · exact h.retained v hv a
  · exact le_antisymm (by simpa [hv,hc v hv a ha] using h.cap v a)
      (used_nonneg h.nonneg v a)

theorem at_center (v : V) (hv : v ∉ R) (a : V) :
    residual x T v a = x v a - used T v a := by
  have hz : joined T v a = 0 := sum_eq_zero fun b _ =>
    h.zero_of_used (h.unused_center hc v hv b) a
  rw [residual,h.unused_center hc v hv,hz,sub_zero,add_zero]

theorem between_centers (v : V) (hv : v ∉ R) (a : V) (ha : a ∉ R) :
    residual x T v a = 0 := by
  rw [h.at_center hc v hv,hc v hv a ha,h.unused_center hc a ha,sub_zero]

theorem residual_nonneg (hx : SubtourFeasible x) (a b : V) : 0 ≤ residual x T a b := by
  by_cases ha : a ∈ R
  · by_cases hb : b ∈ R
    · rw [residual,h.retained a ha,h.retained b hb,sub_zero,sub_zero]
      exact add_nonneg (hx.nonneg _ _) (sum_nonneg fun v _ => h.nonneg v a b)
    rw [residual_symm hx.symm h.symm,h.at_center hc b hb]
    exact sub_nonneg.mpr (by simpa [hb] using h.cap b a)
  · rw [h.at_center hc a ha]
    exact sub_nonneg.mpr (by simpa [ha] using h.cap a b)

end PartialTurns

#print axioms PartialTurns.degree_kept
#print axioms PartialTurns.residual_nonneg
end
end FractionalCuts
