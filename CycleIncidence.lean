import TightPooled
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycle incidence and cut capacity

A cycle connects its support. A vertex that it visits contributes two to the degree.
A cut between ordered pairs counts each undirected edge two times.
-/

namespace PooledRounding

open Finset FractionalCuts

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- A function with the same value at the two ends of each edge in `factorEdges σ` is constant on `σ.support`. -/
theorem cycle_labels (σ : Equiv.Perm V) (hc : σ.IsCycle) (f : V → V)
    (hf : ∀ e ∈ factorEdges σ, f e.1 = f e.2) :
    ∀ i ∈ σ.support, ∀ j ∈ σ.support, f i = f j := by
  have hstep : ∀ v : V, f v = f (σ v) := fun v =>
    hf (v, σ v) ((mem_factorEdges σ v (σ v)).mpr rfl)
  have hpow : ∀ n : ℕ, ∀ v : V, f ((σ ^ n) v) = f v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih (σ v), ← hstep v]
  intro i hi j hj
  obtain ⟨n, hn⟩ := hc.exists_pow_eq (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj)
  rw [← hn, hpow n i]

/-- The degree of `factorMarginal p σ` at `i` is 2 times the sum of weights of permutations that move `i`. -/
theorem marginal_support (p : I → ℝ) (σ : I → Equiv.Perm V) (i : V) :
    degree (factorMarginal p σ) i = 2 * ∑ s, if i ∈ (σ s).support then p s else 0 := by
  unfold degree cutWeight crossWeight factorMarginal
  rw [sum_singleton, sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, sum_add_distrib]
  have h1 : (∑ v ∈ ({i} : Finset V)ᶜ, if σ s i = v then (1 : ℝ) else 0) =
      if i ∈ (σ s).support then 1 else 0 := by
    rw [sum_ite_eq]
    simp [Equiv.Perm.mem_support]
  have h2 : (∑ v ∈ ({i} : Finset V)ᶜ, if σ s v = i then (1 : ℝ) else 0) =
      if i ∈ (σ s).support then 1 else 0 := by
    have hcond : ∀ v : V, (σ s v = i) ↔ (σ s).symm i = v := fun v => by
      rw [eq_comm, Equiv.symm_apply_eq]
    simp_rw [hcond, sum_ite_eq]
    have hne : (σ s).symm i ≠ i ↔ σ s i ≠ i := by
      constructor <;> intro h heq
      · exact h ((Equiv.symm_apply_eq (σ s)).mpr heq.symm)
      · exact h (((Equiv.symm_apply_eq (σ s)).mp heq).symm)
    simp [Equiv.Perm.mem_support, hne]
  rw [h1, h2]
  split_ifs <;> ring

/-- A symmetric matrix gives equal capacities in the two directions of a cut. -/
theorem ordered_capacity (x : V → V → ℝ) (hs : ∀ i j, x i j = x j i)
    (t : ℝ) (A : Finset V) :
    (∑ e : V × V, if e.1 ∈ A ↔ e.2 ∈ A then 0 else t * x e.1 e.2 / 2) =
       t * cutWeight x A := by
  rw [Fintype.sum_prod_type, ← sum_add_sum_compl A]
  have hA :
      (∑ i ∈ A, ∑ j : V, if i ∈ A ↔ j ∈ A then 0 else t * x i j / 2) =
        (t / 2) * cutWeight x A := by
    unfold cutWeight crossWeight
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_sum_compl A, mul_sum]
    have h1 : (∑ j ∈ A, if i ∈ A ↔ j ∈ A then (0 : ℝ) else t * x i j / 2) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      simp [hi, hj]
    have h2 : (∑ j ∈ Aᶜ, if i ∈ A ↔ j ∈ A then (0 : ℝ) else t * x i j / 2) =
        ∑ j ∈ Aᶜ, t / 2 * x i j := by
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ∉ A := mem_compl.mp hj
      simp only [hi, hj', iff_false, not_true_eq_false, ↓reduceIte]
      ring
    rw [h1, zero_add, h2]
  have hAc :
      (∑ i ∈ Aᶜ, ∑ j : V, if i ∈ A ↔ j ∈ A then 0 else t * x i j / 2) =
        (t / 2) * cutWeight x Aᶜ := by
    unfold cutWeight crossWeight
    rw [compl_compl, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ∉ A := mem_compl.mp hi
    rw [← sum_add_sum_compl A, mul_sum]
    have h1 : (∑ j ∈ A, if i ∈ A ↔ j ∈ A then (0 : ℝ) else t * x i j / 2) =
        ∑ j ∈ A, t / 2 * x i j := by
      refine sum_congr rfl fun j hj => ?_
      simp only [hi', hj, iff_true, ↓reduceIte]
      ring
    have h2 : (∑ j ∈ Aᶜ, if i ∈ A ↔ j ∈ A then (0 : ℝ) else t * x i j / 2) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : j ∉ A := mem_compl.mp hj
      simp [hi', hj']
    rw [h1, h2, add_zero]
  rw [hA, hAc, cutWeight_compl hs A]
  ring

#print axioms cycle_labels
#print axioms marginal_support
#print axioms ordered_capacity

end PooledRounding
