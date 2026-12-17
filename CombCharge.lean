import CombPieces

/-!
A piece with two distinct endpoints has a charge for an internal turn.
-/

namespace FractionalCuts

open Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `charge` uses the turn cost only when the piece has a minimum of two vertices. -/
def charge (A : Finset V) (v a b : V) : ℝ :=
  if 2 ≤ A.card then turn A v a b else 0

omit [Fintype V] in
/-- `turn` is nonnegative. -/
theorem turn_nonneg (A : Finset V) (v a b : V) : 0 ≤ turn A v a b := by
  unfold turn
  split <;> norm_num

omit [Fintype V] in
/-- `charge` is nonnegative. -/
theorem charge_nonneg (A : Finset V) (v a b : V) : 0 ≤ charge A v a b := by
  unfold charge
  split
  · exact turn_nonneg A v a b
  · norm_num

omit [Fintype V] in
/-- A piece with two different internal endpoints contains its turn charge. -/
theorem turn_le_charge (A : Finset V) (v a b : V) (hab : a ≠ b) (hv : v ∉ A) :
    turn A v a b ≤ charge A v a b := by
  by_cases hcard : 2 ≤ A.card
  · simp [charge, hcard]
  · by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · have hpair : ({a, b} : Finset V) ⊆ A := by
        intro u hu
        rw [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ha
        · exact hb
      have htwo : 2 ≤ A.card := by
        rw [← card_pair hab]
        exact card_le_card hpair
      exact (hcard htwo).elim
    · simp [turn, charge, hcard, hv, ha, hb]
    · simp [turn, charge, hcard, hv, ha, hb]
    · simp [turn, charge, hcard, hv, ha, hb]

#print axioms turn_nonneg
#print axioms charge_nonneg
#print axioms turn_le_charge

end FractionalCuts
