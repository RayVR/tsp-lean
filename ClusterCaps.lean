import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cap cycles for clustered ports

Each mark gives a triangle. A second permutation connects the other ports.
-/

namespace RailBridge

open Finset

noncomputable section

variable {X : Type}

def clusterCaps (R P : Equiv.Perm X) : Equiv.Perm ((X × Bool) × Bool) where
  toFun j := match j with
    | ((x, false), false) => ((R x, false), true)
    | ((x, false), true) => ((R.symm x, true), false)
    | ((x, true), false) => ((x, false), false)
    | ((x, true), true) => ((P x, true), true)
  invFun j := match j with
    | ((x, false), false) => ((x, true), false)
    | ((x, false), true) => ((R.symm x, false), false)
    | ((x, true), false) => ((R x, false), true)
    | ((x, true), true) => ((P.symm x, true), true)
  left_inv j := by
    obtain ⟨⟨x, s⟩, t⟩ := j
    cases s <;> cases t <;> simp
  right_inv j := by
    obtain ⟨⟨x, s⟩, t⟩ := j
    cases s <;> cases t <;> simp

@[simp] theorem clusterCaps_false_false (R P : Equiv.Perm X) (x : X) :
    clusterCaps R P ((x, false), false) = ((R x, false), true) := rfl

@[simp] theorem clusterCaps_false_true (R P : Equiv.Perm X) (x : X) :
    clusterCaps R P ((x, false), true) = ((R.symm x, true), false) := rfl

@[simp] theorem clusterCaps_true_false (R P : Equiv.Perm X) (x : X) :
    clusterCaps R P ((x, true), false) = ((x, false), false) := rfl

@[simp] theorem clusterCaps_true_true (R P : Equiv.Perm X) (x : X) :
    clusterCaps R P ((x, true), true) = ((P x, true), true) := rfl

theorem clusterCaps_ne (R P : Equiv.Perm X) (hR : ∀ i, R i ≠ i)
    (h2 : ∀ i, P (P i) ≠ i) (j : (X × Bool) × Bool) :
    j.1 ≠ (clusterCaps R P j).1 := by
  obtain ⟨⟨x, s⟩, t⟩ := j
  cases s <;> cases t
  · simp only [clusterCaps_false_false]
    intro h
    exact hR x (congrArg Prod.fst h).symm
  · simp
  · simp
  · simp only [clusterCaps_true_true, ne_eq, Prod.mk.injEq, Bool.true_eq]
    intro hx
    exact h2 x ((congrArg P hx.1).symm.trans hx.1.symm)

theorem clusterCaps_two (R P : Equiv.Perm X) (h2 : ∀ i, P (P i) ≠ i)
    (j : (X × Bool) × Bool) :
    clusterCaps R P (clusterCaps R P j) ≠ j := by
  obtain ⟨⟨x, s⟩, t⟩ := j
  cases s <;> cases t
  · simp
  · simp
  · simp
  · simpa using h2 x

private theorem three_bool_count (a b c : Bool) :
    (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) +
      (if b ≠ c then 1 else 0) =
        2 * (if a ≠ b ∨ a ≠ c then 1 else 0 : ℕ) := by
  cases a <;> cases b <;> cases c <;> decide

theorem clusterCaps_count [Fintype X] [DecidableEq X]
    (R P : Equiv.Perm X) (g : X × Bool → Bool) :
    let a := fun i ↦ g (i, false)
    let b := fun i ↦ g (i, true)
    (univ.filter fun j : (X × Bool) × Bool ↦
      g j.1 ≠ g (clusterCaps R P j).1).card =
      2 * (univ.filter fun i ↦ a i ≠ a (R i) ∨ a i ≠ b i).card +
        (univ.filter fun i ↦ b i ≠ b (P i)).card := by
  dsimp
  let a : X → Bool := fun i ↦ g (i, false)
  let b : X → Bool := fun i ↦ g (i, true)
  have hleft :
      (univ.filter fun j : (X × Bool) × Bool ↦
        g j.1 ≠ g (clusterCaps R P j).1).card =
      ∑ i, ((if b i ≠ b (P i) then 1 else 0) +
        (if b i ≠ a i then 1 else 0) +
        ((if a i ≠ b (R.symm i) then 1 else 0) +
          if a i ≠ a (R i) then 1 else 0)) := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [Fintype.sum_bool, clusterCaps_false_false, clusterCaps_false_true,
      clusterCaps_true_false, clusterCaps_true_true, a, b]
  have hreindex :
      (∑ i, if a i ≠ b (R.symm i) then 1 else 0) =
        ∑ i, if a (R i) ≠ b i then 1 else 0 := by
    simpa using (Equiv.sum_comp R
      (fun i ↦ if a i ≠ b (R.symm i) then (1 : ℕ) else 0)).symm
  have hmiddle :
      (∑ i, ((if a i ≠ a (R i) then 1 else 0) +
        (if a i ≠ b i then 1 else 0) +
        (if a (R i) ≠ b i then 1 else 0))) =
      2 * (∑ i, if a i ≠ a (R i) ∨ a i ≠ b i then 1 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    exact three_bool_count (a i) (a (R i)) (b i)
  simp only [sum_add_distrib] at hmiddle
  have hba :
      (∑ i, if b i ≠ a i then 1 else 0) =
        ∑ i, if a i ≠ b i then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases h : a i = b i
    · simp [h]
    · have hb : b i ≠ a i := fun e ↦ h e.symm
      simp [h, hb]
  rw [hleft]
  have hreorder :
      (∑ i, ((if b i ≠ b (P i) then 1 else 0) +
        (if b i ≠ a i then 1 else 0) +
        ((if a i ≠ b (R.symm i) then 1 else 0) +
          if a i ≠ a (R i) then 1 else 0))) =
      (∑ i, if b i ≠ b (P i) then 1 else 0) +
        ((∑ i, if a i ≠ a (R i) then 1 else 0) +
        (∑ i, if a i ≠ b i then 1 else 0) +
        (∑ i, if a i ≠ b (R.symm i) then 1 else 0)) := by
    simp only [sum_add_distrib]
    rw [hba]
    ac_rfl
  rw [hreorder, hreindex]
  rw [hmiddle]
  rw [sum_boole (α := ℕ) (fun i ↦ a i ≠ a (R i) ∨ a i ≠ b i) univ]
  rw [sum_boole (α := ℕ) (fun i ↦ b i ≠ b (P i)) univ]
  simp only [a, b]
  ac_rfl

#print axioms clusterCaps
#print axioms clusterCaps_ne
#print axioms clusterCaps_two
#print axioms clusterCaps_count

end

end RailBridge
