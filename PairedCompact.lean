import TurnBalance

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- The row equations give a closed subset of a compact box. -/
theorem paired_compact (hx : SubtourFeasible x) : IsCompact {T | Paired x T} := by
  have hc (v a : V) : Continuous (fun T : V → V → V → ℝ => used T v a) :=
    continuous_finset_sum _ fun b _ =>
      (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply v))
  have hclosed : IsClosed {T | Paired x T} := by
    have he : {T | Paired x T} = {T | PartialTurns x ∅ T} ∩
        ⋂ v, ⋂ a, {T | used T v a = x v a} := by
      ext T
      simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Paired]
    rw [he]
    exact (isClosed_partialTurns _ _).inter (isClosed_iInter fun v =>
      isClosed_iInter fun a => isClosed_eq (hc v a) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hclosed fun _ h => partialTurns_mem_Icc hx ∅ h.1

#print axioms paired_compact
end
end FractionalCuts
