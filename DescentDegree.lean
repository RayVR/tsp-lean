import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A local bound on the monochromatic degree

A coloring that minimizes the number of monochromatic edges is optimal at each vertex.
At most one third of the incident edges have the color of that vertex at their other end.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I]

private def colorScore (d : V → I × I) (c : I → Fin 3) : ℕ :=
  ∑ v, if c (d v).1 = c (d v).2 then 1 else 0

def otherEnd (d : V → I × I) (i : I) (v : V) : I :=
  if (d v).1 = i then (d v).2 else (d v).1

private def colorCount (d : V → I × I) (c : I → Fin 3)
    (i : I) (a : Fin 3) : ℕ :=
  ((Finset.univ.filter fun v ↦ (d v).1 = i ∨ (d v).2 = i).filter
    fun v ↦ c (otherEnd d i v) = a).card

omit [DecidableEq V] [Fintype I] in
private theorem mono_eq_colorCount (d : V → I × I)
    (hl : ∀ v, (d v).1 ≠ (d v).2) (c : I → Fin 3) (i : I) :
    ((Finset.univ.filter fun v ↦ c (d v).1 = c (d v).2).filter
      fun v ↦ (d v).1 = i ∨ (d v).2 = i).card = colorCount d c i (c i) := by
  congr 1
  ext v
  by_cases h₁ : (d v).1 = i
  · have h₂ : (d v).2 ≠ i := by
      intro h
      exact hl v (h₁.trans h.symm)
    simp [colorCount, otherEnd, h₁, h₂, eq_comm, and_comm]
  · by_cases h₂ : (d v).2 = i
    · have h₁' : i ≠ (d v).1 := Ne.symm h₁
      simp [colorCount, otherEnd, h₁, h₁', h₂, eq_comm, and_comm]
    · simp [colorCount, otherEnd, h₁, h₂]

omit [DecidableEq V] [Fintype I] in
private theorem score_change (d : V → I × I)
    (hl : ∀ v, (d v).1 ≠ (d v).2) (c : I → Fin 3) (i : I) (a : Fin 3) :
    colorScore d (Function.update c i a) + colorCount d c i (c i) =
      colorScore d c + colorCount d c i a := by
  simp only [colorScore, colorCount, Finset.card_filter, Finset.filter_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h₁ : (d v).1 = i
  · have h₂ : (d v).2 ≠ i := by
      intro h
      exact hl v (h₁.trans h.symm)
    have hu₁ : Function.update c i a (d v).1 = a := by
      rw [h₁]
      exact Function.update_self i a c
    have hu₂ : Function.update c i a (d v).2 = c (d v).2 :=
      Function.update_of_ne h₂ a c
    simp [otherEnd, h₁, h₂, hu₁, hu₂, eq_comm, add_comm]
  · by_cases h₂ : (d v).2 = i
    · have h₁' : i ≠ (d v).1 := Ne.symm h₁
      have hu₁ : Function.update c i a (d v).1 = c (d v).1 :=
        Function.update_of_ne h₁ a c
      have hu₂ : Function.update c i a (d v).2 = a := by
        rw [h₂]
        exact Function.update_self i a c
      simp [otherEnd, h₁, h₁', h₂, hu₁, hu₂, eq_comm, add_comm]
    · have hu₁ : Function.update c i a (d v).1 = c (d v).1 :=
        Function.update_of_ne h₁ a c
      have hu₂ : Function.update c i a (d v).2 = c (d v).2 :=
        Function.update_of_ne h₂ a c
      simp [otherEnd, h₁, h₂, hu₁, hu₂]

omit [DecidableEq V] [Fintype I] in
private theorem sum_colorCount (d : V → I × I) (c : I → Fin 3) (i : I) :
    ∑ a, colorCount d c i a =
      (Finset.univ.filter fun v ↦ (d v).1 = i ∨ (d v).2 = i).card := by
  have hcount (a : Fin 3) : colorCount d c i a =
      ∑ v, if ((d v).1 = i ∨ (d v).2 = i) ∧ c (otherEnd d i v) = a then 1 else 0 := by
    rw [colorCount, Finset.filter_filter, Finset.card_filter]
  rw [show (∑ a, colorCount d c i a) =
      ∑ a, ∑ v, if ((d v).1 = i ∨ (d v).2 = i) ∧
        c (otherEnd d i v) = a then 1 else 0 by
      apply Finset.sum_congr rfl
      intro a _
      exact hcount a]
  rw [Finset.sum_comm]
  calc
    (∑ v, ∑ a, if ((d v).1 = i ∨ (d v).2 = i) ∧
        c (otherEnd d i v) = a then 1 else 0) =
        ∑ v, if (d v).1 = i ∨ (d v).2 = i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : (d v).1 = i ∨ (d v).2 = i <;> simp [h]
    _ = (Finset.univ.filter fun v ↦ (d v).1 = i ∨ (d v).2 = i).card := by
      rw [Finset.card_filter]

omit [DecidableEq V] in
/-- A locally optimal three-coloring has at most one third of each vertex's
incident edges monochromatic. -/
theorem descent_degree (d : V → I × I)
    (hl : ∀ v, (d v).1 ≠ (d v).2) :
    ∃ color : I → Fin 3, ∀ i,
      3 * (((Finset.univ.filter fun v ↦ color (d v).1 = color (d v).2).filter
        fun v ↦ (d v).1 = i ∨ (d v).2 = i).card) ≤
      (Finset.univ.filter fun v ↦ (d v).1 = i ∨ (d v).2 = i).card := by
  classical
  obtain ⟨color, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (I → Fin 3)) (colorScore d) Finset.univ_nonempty
  refine ⟨color, ?_⟩
  intro i
  have hleast (a : Fin 3) : colorCount d color i (color i) ≤ colorCount d color i a := by
    have hscore := hmin (Function.update color i a) (Finset.mem_univ _)
    have hchange := score_change d hl color i a
    omega
  rw [mono_eq_colorCount d hl color i]
  calc
    3 * colorCount d color i (color i) =
        ∑ _a : Fin 3, colorCount d color i (color i) := by simp
    _ ≤ ∑ a : Fin 3, colorCount d color i a :=
      Finset.sum_le_sum fun a _ ↦ hleast a
    _ = (Finset.univ.filter fun v ↦ (d v).1 = i ∨ (d v).2 = i).card :=
      sum_colorCount d color i

omit [DecidableEq V] in
/-- Degree at most 17 gives at most five incident monochromatic edges. -/
theorem descent_degree_five (d : V → I × I)
    (hl : ∀ v, (d v).1 ≠ (d v).2)
    (hdegree : ∀ i,
      (Finset.univ.filter fun v ↦ (d v).1 = i ∨ (d v).2 = i).card ≤ 17) :
    ∃ color : I → Fin 3, ∀ i,
      (((Finset.univ.filter fun v ↦ color (d v).1 = color (d v).2).filter
        fun v ↦ (d v).1 = i ∨ (d v).2 = i).card) ≤ 5 := by
  obtain ⟨color, hcolor⟩ := descent_degree d hl
  refine ⟨color, ?_⟩
  intro i
  have h := hcolor i
  have hd := hdegree i
  omega

#print axioms descent_degree
#print axioms descent_degree_five

end

end RailBridge
