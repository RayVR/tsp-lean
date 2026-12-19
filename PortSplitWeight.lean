import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Port weight split on vertices

Each vertex divides into two ports on `V × Bool`.
If a vertex has an `up` neighbor, the `true` port gets the `up` edges and the `false` port gets the other edges.
If a vertex has no `up` neighbor, each port gets half of each incident edge weight.
The product of the two port weights gives a symmetric matrix on `V × Bool` with row sum `1`.
-/

namespace TightChain

open Finset
open scoped BigOperators

private noncomputable def portWeight {V : Type} [Fintype V]
    (up : V → V → Prop) [DecidableRel up] (u v : V) (a : Bool) : ℝ :=
  if ∃ w, up u w then
    if (a = true ↔ up u v) then 1 else 0
  else
    (1 / 2 : ℝ)

private lemma portWeight_nonneg {V : Type} [Fintype V]
    (up : V → V → Prop) [DecidableRel up] (u v : V) (a : Bool) :
    0 ≤ portWeight up u v a := by
  unfold portWeight
  split_ifs <;> norm_num

private lemma portWeight_sum_bool {V : Type} [Fintype V]
    (up : V → V → Prop) [DecidableRel up] (u v : V) :
    (∑ a : Bool, portWeight up u v a) = 1 := by
  rw [Fintype.sum_bool]
  unfold portWeight
  by_cases hu : ∃ w, up u w
  · by_cases huv : up u v <;> simp [hu, huv]
  · simp [hu]
    ring

private lemma portWeight_row_sum {V : Type} [Fintype V]
    (x : V → V → ℝ) (up : V → V → Prop) [DecidableRel up]
    (hx_rows : ∀ u, ∑ v, x u v = 2)
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1)
    (u : V) (a : Bool) :
    (∑ v : V, portWeight up u v a * x u v) = 1 := by
  by_cases hu : ∃ w, up u w
  · cases a
    · have hsplit :
          (∑ v : V, if up u v then x u v else 0) +
            (∑ v : V, portWeight up u v false * x u v) = ∑ v : V, x u v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : up u v <;> simp [portWeight, hu, huv]
      rw [hout u hu, hx_rows u] at hsplit
      linarith
    · have hcongr :
          (∑ v : V, portWeight up u v true * x u v) =
            ∑ v : V, if up u v then x u v else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : up u v <;> simp [portWeight, hu, huv]
      rw [hcongr, hout u hu]
  · have hcongr :
        (∑ v : V, portWeight up u v a * x u v) = ∑ v : V, (1 / 2 : ℝ) * x u v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [portWeight, hu]
    rw [hcongr, ← Finset.mul_sum, hx_rows u]
    ring

/-- A symmetric matrix `x` with row sum `2` gives a symmetric matrix `b` on `V × Bool` with row sum `1`. -/
theorem exists_port_split {V : Type} [Fintype V]
    (x : V → V → ℝ) (up : V → V → Prop) [DecidableRel up]
    (hx_symm : ∀ u v, x u v = x v u)
    (hx_nonneg : ∀ u v, 0 ≤ x u v)
    (hx_rows : ∀ u, ∑ v, x u v = 2)
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1) :
    ∃ b : (V × Bool) → (V × Bool) → ℝ,
      (∀ p q, b p q = b q p) ∧
      (∀ p q, 0 ≤ b p q) ∧
      (∀ p, ∑ q, b p q = 1) ∧
      (∀ u v, (∑ a : Bool, ∑ d : Bool, b (u, a) (v, d)) = x u v) ∧
      (∀ u, (∃ w, up u w) → ∀ v a d, 0 < b (u, a) (v, d) → (a = true ↔ up u v)) := by
  let b : (V × Bool) → (V × Bool) → ℝ := fun p q =>
    portWeight up p.1 q.1 p.2 * portWeight up q.1 p.1 q.2 * x p.1 q.1
  have hinner (u v : V) (a : Bool) :
      (∑ d : Bool, b (u, a) (v, d)) = portWeight up u v a * x u v := by
    calc
      (∑ d : Bool, b (u, a) (v, d))
          = ∑ d : Bool, (portWeight up u v a * x u v) * portWeight up v u d := by
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only [b]
            ring
      _ = (portWeight up u v a * x u v) * ∑ d : Bool, portWeight up v u d := by
            rw [← Finset.mul_sum]
      _ = portWeight up u v a * x u v := by
            rw [portWeight_sum_bool, mul_one]
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    dsimp only [b]
    rw [hx_symm p.1 q.1]
    ring
  · intro p q
    dsimp only [b]
    exact mul_nonneg (mul_nonneg (portWeight_nonneg up p.1 q.1 p.2)
      (portWeight_nonneg up q.1 p.1 q.2)) (hx_nonneg p.1 q.1)
  · rintro ⟨u, a⟩
    rw [Fintype.sum_prod_type]
    simp_rw [hinner]
    exact portWeight_row_sum x up hx_rows hout u a
  · intro u v
    simp_rw [hinner]
    rw [← Finset.sum_mul, portWeight_sum_bool, one_mul]
  · intro u hu v a d hpos
    by_cases hiff : a = true ↔ up u v
    · exact hiff
    · exfalso
      have hw0 : portWeight up u v a = 0 := by
        simp [portWeight, hu, hiff]
      have hb0 : b (u, a) (v, d) = 0 := by
        dsimp only [b]
        rw [hw0, zero_mul, zero_mul]
      linarith

#print axioms exists_port_split

end TightChain
