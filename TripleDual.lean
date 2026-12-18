import TriangleMeasure

/-!
# Dual bounds for triple projections

A price at each vertex and a nonnegative penalty on each selected set
give a lower bound. Check prices only on triples of three different vertices.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Each vertex has total triple weight three. -/
theorem weigh_prices (hu : TripleWeights U) (p : V → ℕ) :
    weigh U (fun a b c => ((p a + p b + p c : ℕ) : ℝ)) = 3 * ∑ a, (p a : ℝ) := by
  have hw := weigh_perimeter hu (fun i j => ((p i + p j : ℕ) : ℝ))
  have he : (fun a b c => ((p a + p b : ℕ) : ℝ) + ((p a + p c : ℕ) : ℝ) +
      ((p b + p c : ℕ) : ℝ)) = (2:ℝ) • (fun a b c => ((p a + p b + p c : ℕ) : ℝ)) := by
    funext a b c
    simp only [Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  rw [he,map_smul,smul_eq_mul,objective_ends hu.feasible] at hw
  linarith

/-- A dual certificate uses only natural numbers after a change of scale.
The result applies to arbitrary edge prices. -/
theorem triple_dual {I : Type} [Fintype I] (hu : TripleWeights U)
    (d : V → V → ℕ) (p : V → ℕ) (S : I → Finset V) (z : I → ℕ)
    (hS : ∀ i, large (S i))
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      p a + p b + p c ≤ d a b + d a c + d b c +
        ∑ i, if a ∈ S i ∧ b ∈ S i ∧ c ∈ S i then z i else 0) :
    3 * ∑ v, (p v : ℝ) ≤ 3 * objective (fun a b => (d a b : ℝ)) (used U) +
      ∑ i, (z i : ℝ) * ((S i).card - (2 : ℝ)) := by
  let f := fun a b c => (d a b : ℝ) + d a c + d b c
  let g := fun i => (z i : ℝ) • contained (S i)
  have hl : weigh U (fun a b c => ((p a + p b + p c : ℕ) : ℝ)) ≤
      weigh U (f + ∑ i, g i) := by
    refine weigh_le_distinct hu ?_
    intro a b c hab hac hbc
    simp only [Pi.add_apply,sum_apply,g,Pi.smul_apply,smul_eq_mul,f]
    have he (i) : (z i : ℝ) * contained (S i) a b c =
        ((if a ∈ S i ∧ b ∈ S i ∧ c ∈ S i then z i else 0 : ℕ) : ℝ) := by
      by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i <;> by_cases hc : c ∈ S i <;>
        norm_num [contained,hits,ha,hb,hc]
    simp_rw [he]
    exact_mod_cast h a b c hab hac hbc
  rw [weigh_prices hu,map_add,map_sum] at hl
  refine hl.trans (add_le_add (weigh_perimeter hu (fun i j => (d i j : ℝ))).le ?_)
  refine sum_le_sum fun i _ => ?_
  dsimp only [g]
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (weigh_contained hu (hS i)) (by positivity)

#print axioms triple_dual
end
end HalfCuts
