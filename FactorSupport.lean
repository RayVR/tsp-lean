import FactorExtraction
import FactorGadget

/-!
# Permitted edges of the two-factor gadget

The lifted point uses only permitted gadget edges.
Its opposite ports have two times the remaining edge capacity.
-/

namespace FactorGadget

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem sum_pair (f : V → V → ℝ) (a b : V) :
    (∑ i, ∑ j, if i = a ∧ j = b then f i j else 0) = f a b := by
  have hi (i : V) :
      (∑ j, if i = a ∧ j = b then f i j else 0) =
        if i = a then f i b else 0 := by
    by_cases hia : i = a
    · subst i
      simp
    · simp [hia]
  simp_rw [hi]
  simp

/-- A first vertex slot has zero weight on all other connections. -/
theorem lift_slot0_support {x : V → V → ℝ} (hx : SubtourFeasible x)
    (a : V) (w : Slot V) (hw : w ∉ outPorts a) :
    lift x (slot0 a) w = 0 := by
  rcases w with ⟨c, _ | d⟩
  · simp [lift, slot0, slot1, port, edgeInd]
  · by_cases hca : c = a
    · subst c
      have hda : d = a := by
        by_contra hne
        exact hw (by simp [outPorts, hne])
      subst d
      simp [lift, slot0, slot1, port, edgeInd, hx.diag_zero]
      have hp := sum_pair x a a
      exact (by simpa [eq_comm] using hp.trans (hx.diag_zero a))
    · simp [lift, slot0, slot1, port, edgeInd, hca]
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      by_cases hai : a = i <;> simp_all

/-- A second vertex slot has zero weight on all other connections. -/
theorem lift_slot1_support {x : V → V → ℝ} (hx : SubtourFeasible x)
    (a : V) (w : Slot V) (hw : w ∉ outPorts a) :
    lift x (slot1 a) w = 0 := by
  rcases w with ⟨c, _ | d⟩
  · unfold lift
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases hij : i = j <;> by_cases hai : a = i <;> by_cases haj : a = j <;>
      simp_all [eq_comm, slot0, slot1, port, edgeInd, hx.diag_zero]
  · by_cases hca : c = a
    · subst c
      have hda : d = a := by
        by_contra hne
        exact hw (by simp [outPorts, hne])
      subst d
      unfold lift
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      by_cases hij : i = j <;> by_cases hai : a = i <;> by_cases haj : a = j <;>
        simp_all [eq_comm, slot0, slot1, port, edgeInd, hx.diag_zero]
    · unfold lift
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      by_cases hij : i = j <;> by_cases hai : a = i <;> by_cases haj : a = j <;>
        simp_all [eq_comm, slot0, slot1, port, edgeInd, hx.diag_zero]

/-- A directed port has zero weight on all other connections. -/
theorem lift_port_support {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a b : V} (hab : a ≠ b) (w : Slot V) (hw : w ∉ portMates a b) :
    lift x (port a b) w = 0 := by
  rcases w with ⟨c, _ | d⟩
  · have hca : c ≠ a := by
      intro h
      subst c
      exact hw (by simp [portMates])
    unfold lift
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp_all [eq_comm, slot0, slot1, port, edgeInd, hx.diag_zero]
  · have hself : ¬(c = a ∧ d = a) := by
      rintro ⟨rfl, rfl⟩
      exact hw (by simp [portMates])
    have hcross : ¬(c = b ∧ d = a) := by
      rintro ⟨rfl, rfl⟩
      exact hw (by simp [portMates])
    unfold lift
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      by_cases hca : c = a <;> by_cases hcb : c = b <;> by_cases hda : d = a <;>
      simp_all [eq_comm, slot0, slot1, port, edgeInd, hx.diag_zero]

/-- Opposite ports have two times the remaining edge capacity. -/
theorem lift_reverse_ports {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a b : V} (hab : a ≠ b) :
    lift x (port a b) (port b a) = 2 - 2 * x a b := by
  let term := fun i j =>
    (x i j * edgeInd (slot0 i) (port i j) (port a b) (port b a) +
      x i j * edgeInd (slot1 i) (port i j) (port a b) (port b a) +
      (if i = j then 0 else 1 - x i j) *
        edgeInd (port i j) (port j i) (port a b) (port b a))
  have hterm (i j : V) : term i j =
      (if i = a ∧ j = b then 1 - x i j else 0) +
        if i = b ∧ j = a then 1 - x i j else 0 := by
    dsimp [term]
    by_cases hij : i = j <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp_all [eq_comm, slot0, slot1, port, edgeInd, hx.diag_zero]
  unfold lift
  change (∑ i, ∑ j, term i j) = _
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_pair, sum_pair, hx.symm]
  ring

#print axioms lift_slot0_support
#print axioms lift_slot1_support
#print axioms lift_port_support
#print axioms lift_reverse_ports

end
end FactorGadget
