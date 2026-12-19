import SquareAxes

/-!
# Disjoint triangles and squares

Each half edge is in a triangle or a square.
The paths of unit edges can have all lengths.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type}

/-- The positive fractional edges are the edges of the specified triangles and squares. -/
structure Mixed [Fintype V] [DecidableEq V] (v : I × Bool × Bool → V)
    (t : T × Fin 3 → V) (x : V → V → ℝ) : Prop extends Frame v x where
  unique : Function.Injective t
  apart : ∀ p q, v p ≠ t q
  tri : ∀ i p q, p ≠ q → x (t (i,p)) (t (i,q)) = 1 / 2
  support : ∀ u w, 0 < x u w → x u w < 1 →
    (∃ i p, (u = v (i,p) ∧ w = v (i,next p)) ∨ (u = v (i,next p) ∧ w = v (i,p))) ∨
    ∃ i p q, p ≠ q ∧ u = t (i,p) ∧ w = t (i,q)

variable [Fintype V] [DecidableEq V] {v : I × Bool × Bool → V}
    {t : T × Fin 3 → V} {x : V → V → ℝ}

theorem Mixed.frac_eq (h : Mixed v t x) {u w : V} (hu : 0 < x u w) (hw : x u w < 1) :
    x u w = 1/2 := by
  rcases h.support u w hu hw with ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨i,p,q,hne,rfl,rfl⟩
  · exact h.half i p
  · rw [h.feasible.symm,h.half]
  exact h.tri i p q hne

#print axioms Mixed.frac_eq

end
end SquareAxes
