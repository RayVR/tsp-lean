import RailJunction

/-!
# Degree and loop properties of the rail junction

Each edge in `RailJunction` connects two different vertices.
Each vertex has degree four.
-/

namespace RailJunction

open Finset RailBridge

theorem loopless (e : E) : (ends e).1 ≠ (ends e).2 := by
  rcases e with i | ⟨i | ⟨i, j⟩, _⟩
  · change (triangle i).1 ≠ (triangle i).2
    revert i
    decide
  · change (short i).1 ≠ (short i).2
    revert i
    decide
  · change (long i j).1 ≠ (long i j).2
    revert i j
    decide

theorem regular (F : V → ℕ) :
    (∑ e, (F (ends e).1 + F (ends e).2)) = 4 * ∑ v, F v := by
  have hV : ∑ v : V, F v =
      F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 +
      F 8 + F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 +
      F 16 + F 17 + F 18 + F 19 + F 20 + F 21 + F 22 + F 23 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
    rfl
  rw [hV, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ends, segment, Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    triangle, short, long, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

#print axioms loopless
#print axioms regular

end RailJunction
