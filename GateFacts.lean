import GateRing

/-!
# Properties of the gate ring

Each vertex in `GateRing` has degree four.
The graph is bipartite and has no loops.
-/

namespace GateRing

open Finset RailBridge

private theorem cell_sum (q : V → ℕ) (i : I) :
    (∑ j : Fin 32, (q (cell i j).1 + q (cell i j).2)) + (q (i, 2) + q (i, 3)) =
      4 * (∑ k : Fin 16, q (i, k)) + (q (i + 1, 2) + q (i + 1, 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, cell,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring!

theorem regular (q : V → ℕ) : ∑ e, (q (edge e).1 + q (edge e).2) = 4 * ∑ v, q v := by
  have h : (∑ i : I, ∑ j : Fin 32, (q (cell i j).1 + q (cell i j).2)) +
        ∑ i : I, (q (i, 2) + q (i, 3)) =
      (∑ i : I, 4 * ∑ k : Fin 16, q (i, k)) + ∑ i : I, (q (i + 1, 2) + q (i + 1, 3)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => cell_sum q i
  have hshift : (∑ i : I, (q (i + 1, 2) + q (i + 1, 3))) = ∑ i : I, (q (i, 2) + q (i, 3)) :=
    Equiv.sum_comp (Equiv.addRight (1 : I)) (fun i : I => q (i, 2) + q (i, 3))
  rw [hshift, ← mul_sum] at h
  simpa only [Fintype.sum_prod_type, edge] using Nat.add_right_cancel h

private def localColor : Fin 16 → Bool :=
  ![true, false, false, true, false, true, true, false,
    false, true, false, true, true, false, true, false]

theorem bipartite : ∃ f : V → Bool, ∀ e, f (edge e).1 ≠ f (edge e).2 :=
  ⟨fun v => localColor v.2, by decide +kernel⟩

theorem loopless (e : E) : (edge e).1 ≠ (edge e).2 := by
  obtain ⟨f, hf⟩ := bipartite
  exact fun h => hf e (congrArg f h)

theorem total_prices :
    (∑ e, price e) = 276 ∧ (∑ e, factorPrice e) = 132 ∧ (∑ e, evenPrice e) = 732 := by
  decide +kernel

theorem pair_cut :
    ∃ u v : V, u ≠ v ∧ boundary edge (fun p => decide (p = u ∨ p = v)) = 4 :=
  ⟨(0, 0), (0, 8), by decide, by decide +kernel⟩

#print axioms regular
#print axioms bipartite
#print axioms loopless
#print axioms total_prices
#print axioms pair_cut

end GateRing
