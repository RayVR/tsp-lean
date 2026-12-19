import MixedUnitDegree

/-!
# Unit degree at square cities

A square city has one unit edge. Each other city has two unit edges.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem Point.noTriangles (h : Point v x) :
    Mixed v (fun p : Empty × Fin 3 => p.1.elim) x := by
  refine ⟨h.toFrame, ?_, ?_, ?_, fun u w hp hl => Or.inl (h.support u w hp hl)⟩
  · intro p
    exact p.1.elim
  · intro _ q
    exact q.1.elim
  · intro i
    exact i.elim

omit [DecidableEq I] in
theorem Point.unit_degree (h : Point v x) (hn : 3 ≤ Fintype.card V) (u : V) :
    (univ.filter fun w => 1 ≤ x u w).card =
      if u ∈ Set.range v then 1 else 2 := by
  classical
  simpa [Set.mem_range] using h.noTriangles.unit_degree hn u

#print axioms Point.unit_degree

end
end SquareAxes
