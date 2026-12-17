import RankOneCuts
import ValidHalfCuts

/-!
# The first Chvátal–Gomory closure by integer objectives

For a symmetric integer objective, select an integer above
all feasible values. The new bound is one less than that
integer. Each undirected edge has one term in the objective.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

def FirstClosure (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧ ∀ (c : V → V → ℤ) (B : ℤ), (∀ a b, c a b = c b a) →
    (∀ z, SubtourFeasible z → objective (fun a b => (c a b : ℝ)) z < B) →
    objective (fun a b => (c a b : ℝ)) x ≤ (B : ℝ) - 1

theorem objective_mono (hx : SubtourFeasible x) {c d : V → V → ℝ}
    (h : ∀ a b, c a b ≤ d a b) : objective c x ≤ objective d x :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (h a b) (hx.nonneg a b)) (by norm_num)

theorem FirstClosure.denominator (hc : FirstClosure x) {k : ℕ} (hk : 0 < k) :
    Denominator k x := by
  intro L h b hl
  let c (a d : V) : ℤ := (coeff L h b a d / k : ℕ)
  let B : ℤ := (rhs L h b / k : ℕ) + (1 : ℤ)
  have hs (a d : V) : c a d = c d a := by simp only [c,coeff_symm L h b a d]
  have hu (z : V → V → ℝ) (hz : SubtourFeasible z) :
      objective (fun a d => (c a d : ℝ)) z < (B : ℝ) := by
    have hw : 0 ≤ (L.map (slack z)).sum := by
      refine List.sum_nonneg fun r hr => ?_
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hne,hp⟩ := (hl S hS).proper
      unfold slack
      linarith [hz.subtour S hne hp]
    have he := coeff_value hz L h b hl
    have hm : (k : ℝ) * objective (fun a d => (c a d : ℝ)) z ≤
        objective (fun a d => (coeff L h b a d : ℝ)) z := by
      rw [← objective_mul]
      refine objective_mono hz fun a d => ?_
      simp only [c,Int.cast_natCast]
      rw [mul_comm]
      exact_mod_cast Nat.div_mul_le_self _ _
    have ht : (rhs L h b : ℝ) < (k : ℝ) * B := by
      have hh := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (rhs L h b / k))
      simp only [B,Int.cast_add,Int.cast_natCast,Int.cast_one]
      rw [mul_comm]
      exact_mod_cast hh
    exact lt_of_mul_lt_mul_left (by linarith : (k : ℝ) * _ < (k : ℝ) * B) (Nat.cast_nonneg _)
  simpa [c,B] using hc.2 c B hs hu

#print axioms FirstClosure.denominator
end
end HalfCuts
