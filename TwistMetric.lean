import TwistThirds

/-!
# The symmetric metric of the twisted prism

An integer potential at each endpoint converts the coefficient
of the cut into a distance of one or two on distinct vertices.
-/

namespace TwistedPrism
open Finset FractionalCuts HalfCuts CutObjectives
noncomputable section

def offset (a : Fin 18) : ℕ := ![1,2,1,2,1,1,2,1,2,1] (node a)

def distance (a b : Fin 18) : ℕ := if a = b then 0 else offset a + offset b - roundedCost a b

def cost (a b : Fin 18) : ℝ := distance a b

theorem distance_range : ∀ a b, a ≠ b → distance a b = 1 ∨ distance a b = 2 := by
  decide +kernel

theorem metric : (∀ a, cost a a = 0) ∧ (∀ a b, a ≠ b → 0 < cost a b) ∧
    (∀ a b, cost a b = cost b a) ∧ (∀ a b d, cost a d ≤ cost a b + cost b d) := by
  have h0 (a : Fin 18) : cost a a = 0 := by simp [cost,distance]
  have he (a b : Fin 18) (hab : a ≠ b) : 1 ≤ cost a b ∧ cost a b ≤ 2 := by
    rcases distance_range _ _ hab with h|h <;> norm_num [cost,h]
  refine ⟨h0,fun a b hab => by linarith [(he _ _ hab).1],?_,?_⟩
  · intro a b
    simp only [cost,distance,roundedCost,coeff_symm sets height 0 a b,add_comm (offset a),
      eq_comm (a := a) (b := b)]
  · intro a b d
    by_cases ha : a = b
    · simp [ha,h0]
    by_cases hb : b = d
    · simp [hb,h0]
    by_cases hd : a = d
    · rw [hd,h0]; linarith [(he _ _ (Ne.symm hb)).1,(he _ _ hb).1]
    linarith [(he _ _ ha).1,(he _ _ hb).1,(he _ _ hd).2]

theorem cost_identity {z : Fin 18 → Fin 18 → ℝ} (hz : SubtourFeasible z) :
    objective cost z + objective (fun a b => (roundedCost a b : ℝ)) z = 52 := by
  have ht : (∑ a, offset a) = 26 := by decide +kernel
  have ho := objective_ends hz offset
  rw [← Nat.cast_sum,ht] at ho
  norm_num at ho
  rw [← objective_add,← ho]
  unfold objective
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · simp [hab,hz.diag_zero]
  have h := distance_range _ _ hab
  simp only [cost,distance,if_neg hab] at h ⊢
  congr 1
  norm_cast
  omega

theorem closure_bound {z : Fin 18 → Fin 18 → ℝ} (hz : SubtourFeasible z)
    (h : Denominator 3 z) : 20 ≤ objective cost z := by
  have hb := h sets height 0 proper
  have hrow : rhs sets height 0 = 98 := by decide +kernel
  rw [hrow] at hb
  change objective (fun a b => (roundedCost a b : ℝ)) z ≤ ((98/3 : ℕ) : ℝ) at hb
  norm_num at hb
  linarith [cost_identity hz]

#print axioms metric
#print axioms cost_identity
#print axioms closure_bound
end
end TwistedPrism
