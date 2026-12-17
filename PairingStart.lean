import TurnBalance

/-!
# Start of a full pairing

Each vertex is one center in a different shortcut problem.
The result gives a full pairing with no cut conditions.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A feasible point on three or more vertices has a full pairing. -/
theorem paired_exists (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ T, Paired x T := by
  have he (v : V) := independent_turns hx ({v} : Finset V)ᶜ
    (by rw [card_compl, card_singleton]; omega)
    (fun u hu w hw => by
      have huv : u = v := by simpa using hu
      have hwv : w = v := by simpa using hw
      rw [huv, hwv]
      exact hx.diag_zero v)
  choose F hF hu using he
  let T (v a b : V) : ℝ := F v v a b
  have hrow (v a : V) : used T v a = x v a := by
    simpa [used, T] using hu v v a
  refine ⟨T, ⟨?_, ?_, ?_, ?_, ?_⟩, hrow⟩
  · exact fun v a b => (hF v).nonneg v a b
  · exact fun v a b => (hF v).symm v a b
  · exact fun v a => (hF v).diag v a
  · exact fun v a => by simp [hrow v a]
  · exact fun S hS => by simp [ProtectedCut] at hS

/-- A set of three or more vertices has a proper subset of two or more vertices. -/
theorem sides_nonempty (hn : 3 ≤ Fintype.card V) : (sides V).Nonempty := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  refine ⟨({v} : Finset V)ᶜ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · rw [card_compl, card_singleton]
    omega
  · intro h
    have hv : v ∈ ({v} : Finset V)ᶜ := h ▸ mem_univ v
    simp at hv

#print axioms paired_exists
#print axioms sides_nonempty
end
end FractionalCuts
