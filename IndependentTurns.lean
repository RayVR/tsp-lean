import MaximumTurns
import SplitNeighbor
import TurnIncrement

/-!
# Shortcuts at independent vertices

A maximum uses the full capacity at each center. If a center has spare capacity,
the residual graph permits a strict increase.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Use all edges at the centers. Keep the cut bounds between retained vertices. -/
theorem independent_turns (hx : SubtourFeasible x) (R : Finset V) (hr : 2 ≤ R.card)
    (hc : ∀ u ∉ R, ∀ v ∉ R, x u v = 0) :
    ∃ T, PartialTurns x R T ∧ ∀ v a, used T v a = if v ∈ R then 0 else x v a := by
  obtain ⟨T,h,hmax⟩ := maximum_turns hx R
  refine ⟨T,h,fun v a => ?_⟩
  by_cases hv : v ∈ R
  · rw [if_pos hv,h.retained v hv]
  rw [if_neg hv]
  refine (show used T v a ≤ x v a by simpa [hv] using h.cap v a).eq_of_not_lt ?_
  intro hlt
  have hs := residual_symm hx.symm h.symm
  have hp : ∀ S, (S ∩ R).Nonempty → (Sᶜ ∩ R).Nonempty → 2 ≤ cutWeight (residual x T) S := by
    intro S ha hb
    rw [cut_residual hx.symm h.symm]
    linarith [h.cuts S ⟨ha,hb⟩]
  have ha : 0 < residual x T v a := by
    rw [h.at_center hc v hv]
    exact sub_pos.mpr hlt
  obtain ⟨b,d,hbd,hb,hd,hgreat⟩ := exists_split_neighbors R v _ hv hr hs
    (h.residual_nonneg hc hx) (h.degree_kept hx) hp (h.between_centers hc v hv) ⟨a,ha⟩
  rw [h.at_center hc v hv] at hb hd
  have hstrict (S : Finset V) (hS : ProtectedCut R S) (ht : turn S v b d ≠ 0) :
      loss T S < cutWeight x S - 2 := by
    have hgt : 2 < cutWeight (residual x T) S := by
      unfold turn at ht
      split at ht
      · rename_i he
        rcases he with ⟨hv',hb',hd'⟩ | ⟨hv',hb',hd'⟩
        · exact hgreat S hS.1 hS.2 hv' hb' hd'
        rw [← cutWeight_compl hs]
        exact hgreat Sᶜ hS.2 (by simpa using hS.1) (by simpa using hv')
          (mem_compl.mpr hb') (mem_compl.mpr hd')
      · exact (ht rfl).elim
    rw [cut_residual hx.symm h.symm] at hgt
    linarith
  obtain ⟨U,hU,hgt⟩ := h.improve v b d hv hbd (sub_pos.mp hb) (sub_pos.mp hd) hstrict
  exact not_lt_of_ge (hmax U hU) hgt

#print axioms independent_turns
end
end FractionalCuts
