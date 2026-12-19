import MixedTriangles

/-!
# Triangle edge counts in a square law

The triangle paths use each triangle edge in two thirds of the samples.
They use no other edge.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V J : Type} [Fintype T] [Fintype V] [DecidableEq V]
    [Fintype J]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : J → V → Bool} {M : J → I → Bool}

/-- The triangle tables use only triangle edges. -/
theorem Mixed.triWalk_sum_zero (h : Mixed v t x) (u w : V)
    (he : ∀ i p q, p ≠ q →
      ¬((u = t (i,p) ∧ w = t (i,q)) ∨ (u = t (i,q) ∧ w = t (i,p)))) :
    (∑ z : J × Bool, triWalk t (D z.1) u w) = 0 := by
  apply sum_eq_zero
  intro z _
  exact h.triWalk_zero_of_not_edge (D z.1) he

/-- The combined triangle tables meet the two-thirds edge bound. -/
theorem Law.triWalk_edge_bound (hw : Law v x a D M) (h : Mixed v t x)
    (_ht : ∀ j, TriState t (D j)) (u w : V) :
    3 * (∑ z : J × Bool, triWalk t (D z.1) u w) ≤
      2 * Fintype.card (J × Bool) := by
  classical
  by_cases he : ∃ i p q, p ≠ q ∧
      ((u = t (i,p) ∧ w = t (i,q)) ∨ (u = t (i,q) ∧ w = t (i,p)))
  · obtain ⟨i,p,q,hpq,huv⟩ := he
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp_rw [triWalk_edge h.unique (D _) i hpq, Fintype.sum_prod_type,
        Fintype.sum_bool, sum_add_distrib]
      have hp := hw.freq (t (i,p))
      have hq := hw.freq (t (i,q))
      rw [Fintype.card_prod, Fintype.card_bool]
      omega
    · simp_rw [triWalk_symm t (D _) (t (i,q)) (t (i,p)),
        triWalk_edge h.unique (D _) i hpq, Fintype.sum_prod_type,
        Fintype.sum_bool, sum_add_distrib]
      have hp := hw.freq (t (i,p))
      have hq := hw.freq (t (i,q))
      rw [Fintype.card_prod, Fintype.card_bool]
      omega
  · have hz := h.triWalk_sum_zero (D := D) u w (by
      intro i p q hpq huv
      exact he ⟨i,p,q,hpq,huv⟩)
    rw [hz]
    simp

#print axioms Mixed.triWalk_sum_zero
#print axioms Law.triWalk_edge_bound

end
end SquareAxes
