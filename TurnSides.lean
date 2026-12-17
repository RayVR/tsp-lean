import TurnBalance

namespace FractionalCuts

open Finset

theorem local_one_loss {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (h : Paired x T) (S : Finset V) (v : V) :
    (∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, T v a b) =
      (∑ a ∈ S, ∑ b ∈ S, T v a b) +
        2 * ((∑ a ∈ Sᶜ, x v a) - 1) := by
  let I := ∑ a ∈ S, ∑ b ∈ S, T v a b
  let O := ∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, T v a b
  let P := ∑ a ∈ Sᶜ, ∑ b ∈ S, T v a b
  let Q := ∑ a ∈ S, ∑ b ∈ Sᶜ, T v a b
  have hsymm : P = Q := by
    dsimp [P, Q]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact (h.1.symm v a b).symm
  have hin : I + Q = ∑ a ∈ S, x v a := by
    dsimp [I, Q]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_add_sum_compl]
    exact h.2 v a
  have hout : P + O = ∑ a ∈ Sᶜ, x v a := by
    dsimp [P, O]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_add_sum_compl]
    exact h.2 v a
  have hrow : (∑ a ∈ S, x v a) + ∑ a ∈ Sᶜ, x v a = 2 := by
    rw [Finset.sum_add_sum_compl]
    exact hx.row_sum v
  dsimp [I, O] at hin hout ⊢
  linarith

theorem one_loss_eq {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (h : Paired x T) (S : Finset V) :
    oneLoss T S = defect T S + 2 * (cutWeight x S - 2) := by
  unfold oneLoss defect tripleMass cutWeight crossWeight
  simp_rw [local_one_loss hx h S]
  rw [Finset.sum_add_distrib]
  ring_nf
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_mul]
  ring

private theorem sum_pair_compl {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (S : Finset V) :
    (∑ a, ∑ b, if a ∉ S ∧ b ∉ S then f a b else 0) =
      ∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, f a b := by
  classical
  have hc : Sᶜ = Finset.univ.filter (fun a => a ∉ S) := by ext; simp
  rw [hc]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

private theorem sum_pair_mem {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (S : Finset V) :
    (∑ a, ∑ b, if a ∈ S ∧ b ∈ S then f a b else 0) =
      ∑ a ∈ S, ∑ b ∈ S, f a b := by
  classical
  have hc : S = Finset.univ.filter (fun a => a ∈ S) := by ext; simp
  conv_rhs => rw [hc]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

theorem two_sides {V : Type} [Fintype V] [DecidableEq V]
    (T : V → V → V → ℝ) (S : Finset V) :
    loss T S = oneLoss T S + oneLoss T Sᶜ := by
  classical
  unfold loss oneLoss turn
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    simpa [hv] using sum_pair_compl (T v) S
  · apply Finset.sum_congr rfl
    intro v hv
    have hvS : v ∉ S := by simpa using hv
    simpa [hv, hvS] using sum_pair_mem (T v) S

#print axioms local_one_loss
#print axioms one_loss_eq
#print axioms two_sides

end FractionalCuts
