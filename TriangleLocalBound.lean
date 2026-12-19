import Mathlib

/-!
# A local parity bound

Counts with one common parity and at most one zero have a sharp sum bound.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

private theorem parity_sum_bound {J : Type} [Fintype J] [DecidableEq J]
    (hcard : 2 ≤ Fintype.card J) (r : J) (c : J → ℕ)
    (hpar : ∀ j, Even (c j) ↔ Even (c r))
    (hzero : ∀ i j, c i = 0 → c j = 0 → i = j) :
    Fintype.card J + (if Even (c r) then Fintype.card J - 2 else 0) +
      (if Even (c r) ∧ ∀ j, 0 < c j then 2 else 0) ≤ ∑ j, c j := by
  by_cases he : Even (c r)
  · by_cases hp : ∀ j, 0 < c j
    · have htwo (j : J) : 2 ≤ c j := by
        have hj := (hpar j).mpr he
        obtain ⟨q, hq⟩ := hj
        have hpj := hp j
        omega
      have hs : Fintype.card J * 2 ≤ ∑ j, c j := by
        calc
          Fintype.card J * 2 = ∑ _j : J, 2 := by simp
          _ ≤ ∑ j, c j := sum_le_sum fun j _ => htwo j
      rw [if_pos he, if_pos ⟨he, hp⟩]
      omega
    · have hnot := hp
      push_neg at hp
      obtain ⟨z, hz⟩ := hp
      have hz0 : c z = 0 := Nat.eq_zero_of_le_zero hz
      have htwo (j : J) (hj : j ∈ (univ.erase z : Finset J)) : 2 ≤ c j := by
        have hjz : j ≠ z := (mem_erase.mp hj).1
        have hjpos : 0 < c j := Nat.pos_of_ne_zero fun hj0 =>
          hjz (hzero j z hj0 hz0)
        have hje := (hpar j).mpr he
        obtain ⟨q, hq⟩ := hje
        omega
      have hs : 2 * (Fintype.card J - 1) ≤ ∑ j, c j := by
        calc
          2 * (Fintype.card J - 1) = ∑ _j ∈ (univ.erase z : Finset J), 2 := by
            simp [Nat.mul_comm]
          _ ≤ ∑ j ∈ (univ.erase z : Finset J), c j :=
            sum_le_sum fun j hj => htwo j hj
          _ = ∑ j, c j := by
            rw [← sum_erase_add _ _ (mem_univ z), hz0]
            simp
      rw [if_pos he, if_neg (fun h => hnot h.2)]
      simp only [add_zero]
      omega
  · have hone (j : J) : 1 ≤ c j := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hj
      have : Even (c r) := (hpar j).mp (by simp [hj])
      exact he this
    have hs : Fintype.card J ≤ ∑ j, c j := by
      calc
        Fintype.card J = ∑ _j : J, 1 := by simp
        _ ≤ ∑ j, c j := sum_le_sum fun j _ => hone j
    simpa [he] using hs

/-- The count at one endpoint, one step, or the other endpoint. -/
def triangleCount {L : ℕ} (A : Fin L → ℕ) (a b : ℕ) : Fin L ⊕ Bool → ℕ
  | .inl t => A t
  | .inr false => a
  | .inr true => b

/-- A path and its two cap incidences satisfy the sharp local lower bound. -/
theorem triangle_local_bound {L : ℕ} (A : Fin L → ℕ) (a b : ℕ)
    (hA : ∀ t, Even (A t) ↔ Even a) (hb : Even b ↔ Even a)
    (hzero : ∀ i j : Fin L ⊕ Bool,
      triangleCount A a b i = 0 → triangleCount A a b j = 0 → i = j) :
    a + b + ∑ t, A t ≥
      (L + 2) + (if Even a then L else 0) +
        (if Even a ∧ 0 < a ∧ 0 < b ∧ ∀ t, 0 < A t then 2 else 0) := by
  let c := triangleCount A a b
  have hcard : 2 ≤ Fintype.card (Fin L ⊕ Bool) := by simp
  have hpar : ∀ j, Even (c j) ↔ Even (c (.inr false)) := by
    intro j
    cases j with
    | inl t => exact hA t
    | inr q => cases q <;> simp [c, triangleCount, hb]
  have h := parity_sum_bound hcard (.inr false) c hpar hzero
  have hpos : (∀ j, 0 < c j) ↔ 0 < a ∧ 0 < b ∧ ∀ t, 0 < A t := by
    constructor
    · intro h
      exact ⟨h (.inr false), h (.inr true), fun t => h (.inl t)⟩
    · rintro ⟨ha, hb, hA⟩ j
      cases j with
      | inl t => exact hA t
      | inr q => cases q <;> assumption
  simp only [hpos] at h
  simp only [c, triangleCount, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, Fintype.sum_sum_type, Fintype.sum_bool,
    Nat.add_sub_cancel] at h
  simpa only [add_comm, add_left_comm, add_assoc] using h

#print axioms triangle_local_bound

end

end RailBridge.Subdivision
