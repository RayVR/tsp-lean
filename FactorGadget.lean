import CutObjectives
import OddMatching
import Mathlib.Tactic

/-!
# A perfect matching gadget for simple 2-factors

Each initial edge has two slot edges and one capacity edge.
The capacity edge connects the two ports for the initial edge.
-/

namespace FactorGadget

open Finset FractionalCuts CutObjectives OddMatching

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def slot0 (a : V) : V × Option V := (a, none)

def slot1 (a : V) : V × Option V := (a, some a)

def port (a b : V) : V × Option V := (a, some b)

def lift (x : V → V → ℝ) (u v : V × Option V) : ℝ :=
  ∑ a, ∑ b,
    (x a b * edgeInd (slot0 a) (port a b) u v +
      x a b * edgeInd (slot1 a) (port a b) u v +
      (if a = b then 0 else 1 - x a b) *
        edgeInd (port a b) (port b a) u v)

private theorem sum_edgeInd_row {W : Type} [Fintype W] [DecidableEq W]
    (p q u : W) :
    (∑ v, edgeInd p q u v) =
      (if u = p then 1 else 0) + if u = q then 1 else 0 := by
  unfold edgeInd
  rw [sum_add_distrib]
  have h₁ : (∑ v : W, if u = p ∧ v = q then (1 : ℝ) else 0) =
      if u = p then 1 else 0 := by
    by_cases h : u = p
    · subst u
      simp
    · simp [h]
  have h₂ : (∑ v : W, if u = q ∧ v = p then (1 : ℝ) else 0) =
      if u = q then 1 else 0 := by
    by_cases h : u = q
    · subst u
      simp
    · simp [h]
  rw [h₁, h₂]

private theorem sum_pair_if {W : Type} [Fintype W] [DecidableEq W]
    (f : W → W → ℝ) (p q : W) :
    (∑ u, ∑ v, if p = u ∧ q = v then f u v else 0) = f p q := by
  calc
    _ = ∑ u, if p = u then ∑ v, if q = v then f u v else 0 else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases hu : p = u <;> simp [hu]
    _ = _ := by simp

private theorem sum_first_if {W : Type} [Fintype W] [DecidableEq W]
    (f : W → W → ℝ) (p : W) :
    (∑ u, ∑ v, if p = u then f u v else 0) = ∑ v, f p v := by
  simp

private theorem sum_pair_mul {W : Type} [Fintype W] [DecidableEq W]
    (f : W → W → ℝ) (p q : W) :
    (∑ u, ∑ v, f u v * if p = u ∧ q = v then 1 else 0) = f p q := by
  calc
    _ = ∑ u, ∑ v, if p = u ∧ q = v then f u v else 0 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      split <;> ring
    _ = _ := sum_pair_if f p q

private theorem sum_pair_mul_swap {W : Type} [Fintype W] [DecidableEq W]
    (f : W → W → ℝ) (p q : W) :
    (∑ u, ∑ v, f u v * if q = v ∧ p = u then 1 else 0) = f p q := by
  simpa only [and_comm] using sum_pair_mul f p q

private theorem sum_first_mul {W : Type} [Fintype W] [DecidableEq W]
    (f : W → W → ℝ) (p : W) :
    (∑ u, ∑ v, f u v * if p = u then 1 else 0) = ∑ v, f p v := by
  calc
    _ = ∑ u, ∑ v, if p = u then f u v else 0 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      split <;> ring
    _ = _ := sum_first_if f p

private theorem sum_same_mul_zero {W : Type} [Fintype W] [DecidableEq W]
    (f : W → W → ℝ) {p q : W} (hpq : p ≠ q) :
    (∑ u, ∑ v, f u v * if p = u ∧ q = u then 1 else 0) = 0 := by
  apply sum_eq_zero
  intro u _
  have h : ¬ (p = u ∧ q = u) := fun h => hpq (h.1.trans h.2.symm)
  simp [h]

theorem lift_symm (x : V → V → ℝ) (u v : V × Option V) :
    lift x u v = lift x v u := by
  unfold lift
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [edgeInd_symm]

theorem lift_diag (x : V → V → ℝ) (hx : ∀ a, x a a = 0)
    (u : V × Option V) :
    lift x u u = 0 := by
  rcases u with ⟨u, o⟩
  unfold lift
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases hab : a = b
  · subst b
    simp [slot0, slot1, port, hx, edgeInd]
  · have hslot0 : slot0 a ≠ port a b := by simp [slot0, port]
    have hslot1 : slot1 a ≠ port a b := by simp [slot1, port, hab]
    have hport : port a b ≠ port b a := by
      intro h
      have : a = b := congrArg Prod.fst h
      exact hab this
    simp [edgeInd_diag_zero hslot0, edgeInd_diag_zero hslot1,
      edgeInd_diag_zero hport, hab]

theorem lift_nonneg {x : V → V → ℝ}
    (hx0 : ∀ a b, 0 ≤ x a b) (hx1 : ∀ a b, x a b ≤ 1)
    (u v : V × Option V) :
    0 ≤ lift x u v := by
  unfold lift
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  have h0 := edgeInd_nonneg (slot0 a) (port a b) u v
  have h1 := edgeInd_nonneg (slot1 a) (port a b) u v
  have hp := edgeInd_nonneg (port a b) (port b a) u v
  split_ifs with hab
  · exact add_nonneg (add_nonneg (mul_nonneg (hx0 a b) h0)
      (mul_nonneg (hx0 a b) h1)) (mul_nonneg (by norm_num) hp)
  · have hc : 0 ≤ 1 - x a b := sub_nonneg.mpr (hx1 a b)
    exact add_nonneg (add_nonneg (mul_nonneg (hx0 a b) h0)
      (mul_nonneg (hx0 a b) h1)) (mul_nonneg hc hp)

private theorem lift_row_formula (x : V → V → ℝ) (u : V × Option V) :
    (∑ v, lift x u v) =
      ∑ a, ∑ b,
        (x a b * ((if u = slot0 a then 1 else 0) +
            if u = port a b then 1 else 0) +
          x a b * ((if u = slot1 a then 1 else 0) +
            if u = port a b then 1 else 0) +
          (if a = b then 0 else 1 - x a b) *
            ((if u = port a b then 1 else 0) +
              if u = port b a then 1 else 0)) := by
  unfold lift
  calc
    (∑ v, ∑ a, ∑ b,
        (x a b * edgeInd (slot0 a) (port a b) u v +
          x a b * edgeInd (slot1 a) (port a b) u v +
          (if a = b then 0 else 1 - x a b) *
            edgeInd (port a b) (port b a) u v)) =
        ∑ a, ∑ b, ∑ v,
          (x a b * edgeInd (slot0 a) (port a b) u v +
            x a b * edgeInd (slot1 a) (port a b) u v +
            (if a = b then 0 else 1 - x a b) *
              edgeInd (port a b) (port b a) u v) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      simp only [sum_add_distrib, ← Finset.mul_sum, sum_edgeInd_row]

theorem lift_row_slot0 {x : V → V → ℝ}
    (hx : SubtourFeasible x) (a : V) :
    (∑ v, lift x (slot0 a) v) = 2 := by
  rw [lift_row_formula]
  simp only [slot0, slot1, port, Prod.mk.injEq, false_and, ↓reduceIte,
    Option.some.injEq]
  simpa using hx.row_sum a

theorem lift_row_slot1 {x : V → V → ℝ}
    (hx : SubtourFeasible x) (a : V) :
    (∑ v, lift x (slot1 a) v) = 2 := by
  rw [lift_row_formula]
  simp only [slot0, slot1, port, Prod.mk.injEq, Option.some.injEq,
    Option.some_ne_none, false_and, ↓reduceIte]
  simp_rw [show ∀ b : V, (a = b ∧ a = b) = (a = b) by simp]
  simp_rw [Finset.sum_add_distrib]
  ring_nf
  simp_rw [Finset.sum_add_distrib]
  simp only [and_false, ite_false, mul_zero, sum_const_zero, zero_add]
  rw [sum_pair_mul]
  rw [sum_first_mul]
  rw [sum_pair_mul]
  have hlast :
      (∑ u, ∑ v, (if u = v then 0 else 1 - x u v) *
        if a = v ∧ a = u then 1 else 0) =
        (if a = a then 0 else 1 - x a a) :=
    sum_pair_mul_swap (fun u v => if u = v then 0 else 1 - x u v) a a
  rw [hlast]
  simp [hx.diag_zero, hx.row_sum]

theorem lift_row_port {x : V → V → ℝ}
    (hx : SubtourFeasible x) (a b : V) (hab : a ≠ b) :
    (∑ v, lift x (port a b) v) = 2 := by
  rw [lift_row_formula]
  simp only [slot0, slot1, port, Prod.mk.injEq, Option.some.injEq,
    Option.some_ne_none, false_and, ↓reduceIte]
  simp_rw [Finset.sum_add_distrib]
  ring_nf
  simp_rw [Finset.sum_add_distrib]
  simp only [and_false, ite_false, mul_zero, sum_const_zero, zero_add]
  rw [sum_pair_mul]
  rw [sum_same_mul_zero _ hab]
  rw [sum_pair_mul]
  have hlast :
      (∑ u, ∑ v, (if u = v then 0 else 1 - x u v) *
        if a = v ∧ b = u then 1 else 0) =
        (if b = a then 0 else 1 - x b a) :=
    sum_pair_mul_swap (fun u v => if u = v then 0 else 1 - x u v) b a
  rw [hlast]
  simp [hab, hab.symm, hx.diag_zero, hx.symm]
  ring

theorem lift_row {x : V → V → ℝ}
    (hx : SubtourFeasible x) (u : V × Option V) :
    (∑ v, lift x u v) = 2 := by
  rcases u with ⟨a, _ | b⟩
  · exact lift_row_slot0 hx a
  · by_cases hab : a = b
    · subst b
      exact lift_row_slot1 hx a
    · exact lift_row_port hx a b hab

/-- The lifted matrix has the symmetry, diagonal, nonnegative, and row fields of a matching point. -/
theorem lift_point_fields {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hx1 : ∀ a b, x a b ≤ 1) :
    (∀ u v, lift x u v = lift x v u) ∧
      (∀ u, lift x u u = 0) ∧
      (∀ u v, 0 ≤ lift x u v) ∧
      ∀ u, ∑ v, lift x u v = 2 := by
  exact ⟨lift_symm x, lift_diag x hx.diag_zero,
    lift_nonneg hx.nonneg hx1, lift_row hx⟩

/-- The gadget cut is the sum of the cut values of its gadget edges. -/
theorem cutWeight_lift (x : V → V → ℝ)
    (S : Finset (V × Option V)) :
    cutWeight (lift x) S =
      ∑ a, ∑ b,
        (x a b * delta S (slot0 a) (port a b) +
          x a b * delta S (slot1 a) (port a b) +
          (1 - x a b) * delta S (port a b) (port b a)) := by
  rw [← objective_delta (lift_symm x) S]
  rw [objective_comm]
  change objective
    (fun u v => ∑ a, ∑ b,
      (x a b * edgeInd (slot0 a) (port a b) u v +
        x a b * edgeInd (slot1 a) (port a b) u v +
        (if a = b then 0 else 1 - x a b) *
          edgeInd (port a b) (port b a) u v)) (delta S) = _
  rw [objective_sum (delta S) univ]
  apply sum_congr rfl
  intro a _
  rw [objective_sum (delta S) univ]
  apply sum_congr rfl
  intro b _
  rw [objective_add, objective_add, objective_mul, objective_mul, objective_mul,
    objective_edge_value (delta_symm S), objective_edge_value (delta_symm S),
    objective_edge_value (delta_symm S)]
  by_cases hab : a = b
  · subst b
    simp [delta]
  simp [hab]

#print axioms lift_symm
#print axioms lift_diag
#print axioms lift_nonneg
#print axioms lift_row_slot0
#print axioms lift_row_slot1
#print axioms lift_row_port
#print axioms lift_row
#print axioms lift_point_fields
#print axioms cutWeight_lift

end
end FactorGadget
