import BalancedTurns
import ShortcutMix

/-!
Cyclic averaging makes each triple symmetric and keeps its total mass.
-/

namespace FractionalCuts

open Finset

noncomputable section

/-- Calculate the mean of a turn weight for its three possible centers. -/
def symmetrizeTurns {V : Type} (T : V → V → V → ℝ) (v a b : V) : ℝ :=
  (T v a b + T a v b + T b a v) / 3

namespace Paired

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

/-- Cyclic averaging gives symmetric triples and keeps all internal mass. -/
theorem symmetric_triples (h : Paired x T) (hx : SubtourFeasible x) :
    let U := symmetrizeTurns T
    (∀ v a b, 0 ≤ U v a b) ∧
      (∀ v a b, U v a b = U v b a) ∧
      (∀ v a b, U v a b = U a v b) ∧
      (∀ v a, U v a a = 0) ∧
      used U = mix x T (1 / 3) ∧
      ∀ S, tripleMass U S = tripleMass T S := by
  dsimp only
  have hnonneg (v a b : V) : 0 ≤ symmetrizeTurns T v a b := by
    unfold symmetrizeTurns
    exact div_nonneg
      (add_nonneg (add_nonneg (h.1.nonneg v a b) (h.1.nonneg a v b))
        (h.1.nonneg b a v)) (by norm_num)
  have harms (v a b : V) :
      symmetrizeTurns T v a b = symmetrizeTurns T v b a := by
    unfold symmetrizeTurns
    rw [h.1.symm v a b, h.1.symm a v b, h.1.symm b a v]
    ring
  have hcenters (v a b : V) :
      symmetrizeTurns T v a b = symmetrizeTurns T a v b := by
    unfold symmetrizeTurns
    rw [h.1.symm b a v]
    ring
  have hzeroArm (a b : V) : T a a b = 0 := by
    have hused := h.2 a a
    rw [hx.diag_zero] at hused
    have hle : T a a b ≤ used T a a := by
      unfold used
      exact single_le_sum (fun c _ => h.1.nonneg a a c) (mem_univ b)
    linarith [h.1.nonneg a a b]
  have hdiag (v a : V) : symmetrizeTurns T v a a = 0 := by
    unfold symmetrizeTurns
    simp only [h.1.diag, h.1.symm a v a, hzeroArm]
    norm_num
  have hused : used (symmetrizeTurns T) = mix x T (1 / 3) := by
    funext v a
    unfold used mix joined
    simp_rw [symmetrizeTurns, div_eq_mul_inv, add_mul]
    simp only [sum_add_distrib, ← sum_mul]
    have hva : (∑ b, T v a b) = x v a := h.2 v a
    have hav : (∑ b, T a v b) = x a v := h.2 a v
    have hj : (∑ b, T b a v) = ∑ b, T b v a :=
      sum_congr rfl fun b _ => h.1.symm b a v
    rw [hva, hav, hj, hx.symm a v]
    ring
  have hmass (S : Finset V) :
      tripleMass (symmetrizeTurns T) S = tripleMass T S := by
    have hswap :
        (∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T a v b) = tripleMass T S := by
      unfold tripleMass
      rw [sum_comm]
    have hcycle :
        (∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T b a v) = tripleMass T S := by
      unfold tripleMass
      calc
        (∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T b a v) =
            ∑ a ∈ S, ∑ b ∈ S, ∑ v ∈ S, T b a v := by
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
        _ = ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T v a b := by
          rw [sum_comm]
    unfold tripleMass
    simp_rw [symmetrizeTurns, div_eq_mul_inv, add_mul]
    simp only [sum_add_distrib, ← sum_mul]
    rw [hswap, hcycle]
    change tripleMass T S * (3 : ℝ)⁻¹ + tripleMass T S * (3 : ℝ)⁻¹ +
      tripleMass T S * (3 : ℝ)⁻¹ = tripleMass T S
    ring
  exact ⟨hnonneg, harms, hcenters, hdiag, hused, hmass⟩

#print axioms symmetric_triples

end Paired

end

end FractionalCuts
