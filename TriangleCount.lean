import TriangleChoice

/-!
# The number of double rails on triangles

Port parity forces each triangle to meet a double rail.
Equality in the total count gives a unique double rail on each triangle.
-/

namespace RailBridge

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

theorem triangle_count (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (P : Finset (I × Bool))
    (hp : ∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) :
    let U := (trianglePorts C).filter fun j ↦ (C.symm j).1 ∈ D
    (trianglePorts C).card ≤ 3 * U.card ∧
      (3 * U.card ≤ (trianglePorts C).card →
        ∀ j ∈ trianglePorts C,
          (if j.1 ∈ D then 1 else 0) +
            (if (C j).1 ∈ D then 1 else 0) +
            (if (C.symm j).1 ∈ D then 1 else 0) = (1 : ℕ)) := by
  let T := trianglePorts C
  let U := T.filter fun j ↦ (C.symm j).1 ∈ D
  let w : I × Bool → ℕ := fun j ↦ if j.1 ∈ D then 1 else 0
  let count := fun j ↦ w j + w (C j) + w (C.symm j)
  have hone (j : I × Bool) (hj : j ∈ T) : 1 ≤ count j := by
    by_cases h₀ : j.1 ∈ D
    · simp [count, w, h₀]
      omega
    by_cases h₁ : (C j).1 ∈ D
    · simp [count, w, h₁]
      omega
    by_cases h₂ : (C.symm j).1 ∈ D
    · simp [count, w, h₂]
    have ha := hp j
    have hb := hp (C j)
    have hc := hp (C.symm j)
    exfalso
    by_cases p₀ : j ∈ P <;> by_cases p₁ : C j ∈ P <;> by_cases p₂ : C.symm j ∈ P <;>
      simp [portDegree, h₀, h₁, h₂, p₀, p₁, p₂,
        triangle_symm_symm (C := C) (j := j) hj] at ha hb hc <;>
      first | exact (show (2 : ZMod 2) ≠ 1 by decide) ha
            | exact (show (2 : ZMod 2) ≠ 1 by decide) hb
            | exact (show (2 : ZMod 2) ≠ 1 by decide) hc
  have hrot (j) : j ∈ T ↔ C j ∈ T :=
    ⟨fun h ↦ trianglePorts_apply h, fun h ↦ by
      simpa using trianglePorts_symm (C := C) (j := C j) h⟩
  have h₁ : ∑ j ∈ T, w (C j) = ∑ j ∈ T, w j :=
    sum_equiv C hrot fun _ _ ↦ rfl
  have h₂ : ∑ j ∈ T, w j = ∑ j ∈ T, w (C.symm j) :=
    sum_equiv C hrot fun _ _ ↦ by simp
  have h₃ : ∑ j ∈ T, w (C.symm j) = U.card := by
    simp [w, U, sum_boole]
  have hsum : ∑ j ∈ T, count j = 3 * U.card := by
    simp only [count, sum_add_distrib, h₁, h₂, h₃]
    omega
  have hlo : T.card ≤ 3 * U.card := by
    rw [← hsum, card_eq_sum_ones]
    exact sum_le_sum hone
  refine ⟨hlo, ?_⟩
  intro hi j hj
  have heq : (∑ _ ∈ T, (1 : ℕ)) = ∑ x ∈ T, count x := by
    rw [hsum, ← card_eq_sum_ones]
    exact hlo.antisymm hi
  exact ((sum_eq_sum_iff_of_le hone).mp heq j hj).symm

#print axioms triangle_count

end RailBridge
