import PartitionCuts

/-!
# Perimeter bound on a line

A real function puts each vertex on a line.
Each pair of vertices in different pieces has a minimum distance of `w`.
The residual removes `w` from the distance on each pair in different pieces.
If a triple has a majority in the block and no pair in one piece,
its residual perimeter is not less than `w`.
-/

namespace FractionalCuts
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The line distance minus `w` on each pair in different pieces. -/
def lineRest (B : Finset (Finset V)) (w : ℝ) (z : V → ℝ) (a b : V) : ℝ :=
  |z a - z b| - (if apart B a b then w else 0)

omit [Fintype V] in
/-- A majority triple that has no pair in one piece has a residual perimeter
not less than `w`. -/
theorem line_perimeter (B : Finset (Finset V)) (w : ℝ) (z : V → ℝ)
    (hs : ∀ a b, apart B a b → w ≤ |z a - z b|) (v a b : V)
    (hm : majority B v a b) (hr : ¬ repeatsPiece B v a b) :
    w ≤ lineRest B w z v a + lineRest B w z v b + lineRest B w z a b := by
  have hva : ¬ ∃ A ∈ B, v ∈ A ∧ a ∈ A := fun ⟨A, hA, h⟩ => hr ⟨A, hA, Or.inl h⟩
  have hvb : ¬ ∃ A ∈ B, v ∈ A ∧ b ∈ A := fun ⟨A, hA, h⟩ => hr ⟨A, hA, Or.inr (Or.inl h)⟩
  have hab : ¬ ∃ A ∈ B, a ∈ A ∧ b ∈ A := fun ⟨A, hA, h⟩ => hr ⟨A, hA, Or.inr (Or.inr h)⟩
  unfold lineRest
  by_cases hv : v ∈ covered B <;> by_cases ha : a ∈ covered B <;> by_cases hb : b ∈ covered B
  · have h1 : apart B v a := ⟨hv, ha, hva⟩
    have h2 : apart B v b := ⟨hv, hb, hvb⟩
    have h3 : apart B a b := ⟨ha, hb, hab⟩
    have hw1 : w ≤ |z v - z a| := hs v a h1
    have hw2 : w ≤ |z v - z b| := hs v b h2
    have hw3 : w ≤ |z a - z b| := hs a b h3
    simp only [if_pos h1, if_pos h2, if_pos h3]
    rcases abs_cases (z v - z a) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (z v - z b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (z a - z b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
  · have h1 : apart B v a := ⟨hv, ha, hva⟩
    have h2 : ¬ apart B v b := fun h => hb h.2.1
    have h3 : ¬ apart B a b := fun h => hb h.2.1
    have hw1 : w ≤ |z v - z a| := hs v a h1
    have htri : |z v - z a| ≤ |z v - z b| + |z a - z b| := by
      rw [abs_sub_comm (z a) (z b)]
      exact abs_sub_le (z v) (z b) (z a)
    simp only [if_pos h1, if_neg h2, if_neg h3]
    linarith
  · have h1 : ¬ apart B v a := fun h => ha h.2.1
    have h2 : apart B v b := ⟨hv, hb, hvb⟩
    have h3 : ¬ apart B a b := fun h => ha h.1
    have hw2 : w ≤ |z v - z b| := hs v b h2
    have htri : |z v - z b| ≤ |z v - z a| + |z a - z b| :=
      abs_sub_le (z v) (z a) (z b)
    simp only [if_neg h1, if_pos h2, if_neg h3]
    linarith
  · exfalso
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact ha h
    · exact hb h
    · exact ha h
  · have h1 : ¬ apart B v a := fun h => hv h.1
    have h2 : ¬ apart B v b := fun h => hv h.1
    have h3 : apart B a b := ⟨ha, hb, hab⟩
    have hw3 : w ≤ |z a - z b| := hs a b h3
    have htri : |z a - z b| ≤ |z v - z a| + |z v - z b| := by
      rw [abs_sub_comm (z v) (z a)]
      exact abs_sub_le (z a) (z v) (z b)
    simp only [if_neg h1, if_neg h2, if_pos h3]
    linarith
  · exfalso
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact hv h
    · exact hv h
    · exact hb h
  · exfalso
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hv h
    · exact hv h
    · exact ha h
  · exfalso
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hv h
    · exact hv h
    · exact ha h

#print axioms line_perimeter

end
end FractionalCuts
