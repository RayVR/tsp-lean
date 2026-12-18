import CutObjectives

namespace HalfCuts

open Finset FractionalCuts TSPRealTours CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A listed Hamiltonian cycle gives a subtour point with the same cost. -/
theorem list_price (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ)
    (hs : ∀ i j, f i j = f j i) (a : V) (l : List V)
    (hl : (a :: l).Nodup) (hc : (a :: l).length = Fintype.card V)
    (hcost : pathCost (fun i j ↦ (f i j : ℝ)) a l a ≤ 1) :
    ∃ x, SubtourFeasible x ∧ objective (fun i j ↦ (f i j : ℝ)) x ≤ 1 := by
  classical
  have hset : (a :: l).toFinset = (univ : Finset V) := by
    apply eq_univ_of_card
    rw [List.toFinset_card_of_nodup hl, hc]
  have ht : IsTour a l := by
    refine ⟨(List.nodup_cons.mp hl).2, (List.nodup_cons.mp hl).1, ?_⟩
    intro v
    have hv : v ∈ (a :: l).toFinset := hset.symm ▸ mem_univ v
    simpa only [List.mem_toFinset, List.mem_cons] using hv
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx, _, ho⟩ := tour_point ht
  refine ⟨x, hx, ?_⟩
  rw [ho (fun i j ↦ (f i j : ℝ)) (fun i j ↦ by
    change (f i j : ℝ) = (f j i : ℝ)
    rw [hs i j])]
  exact hcost

#print axioms list_price

end HalfCuts
