import FiniteRestriction
import CyclicPositions

/-!
# Degree of arcs from finite positions

The endpoint positions give the cyclic arc.
-/

namespace OrderedCycle

open Finset PathSplitSquares

noncomputable section

/-- An equivalence lets the successor test use all label values. -/
theorem next_comp_equiv_iff {V K : Type} (z : K → ℕ) (e : V ≃ K) (u v : V) :
    next (fun w => z (e w)) u v ↔
      e u ≠ e v ∧ ∀ j : K, ¬Between (z (e u)) (z j) (z (e v)) := by
  constructor
  · intro hn
    refine ⟨fun h => hn.1 (e.injective h), ?_⟩
    intro j hj
    exact hn.2 (e.symm j) (by simpa using hj)
  · rintro ⟨huv, hn⟩
    refine ⟨fun h => huv (congrArg e h), ?_⟩
    intro w hw
    exact hn (e w) hw

/-- Each cyclic arc indicator has degree at most two times the placement degree. -/
theorem arc_mem_space {Ω V K : Type} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (D : DegreeSystem Ω) (q : ℕ)
    (z : K → ℕ)
    (p : Ω → (V ≃ K))
    (h : ∀ v j, (fun ω => if p ω v = j then (1 : ℝ) else 0) ∈ D.space q)
    (u v : V) :
    OrderedCycle.x (fun ω w => z (p ω w)) u v ∈ D.space (2 * q) := by
  classical
  let S : Finset V := {u, v}
  have hdepends : ∀ ω τ,
      (∀ w ∈ S, p ω w = p τ w) →
      OrderedCycle.x (fun η w => z (p η w)) u v ω =
        OrderedCycle.x (fun η w => z (p η w)) u v τ := by
    intro ω τ he
    have hu : p ω u = p τ u := he u (by simp [S])
    have hv : p ω v = p τ v := he v (by simp [S])
    have hn : next (fun w => z (p ω w)) u v ↔
        next (fun w => z (p τ w)) u v := by
      rw [next_comp_equiv_iff, next_comp_equiv_iff, hu, hv]
    simp only [OrderedCycle.x]
    rw [if_congr hn rfl rfl]
  have hdegree := degree_restriction D q (fun ω w => p ω w) h S
    (OrderedCycle.x (fun ω w => z (p ω w)) u v) hdepends
  exact D.mono (Nat.mul_le_mul_right q Finset.card_le_two) hdegree

#print axioms next_comp_equiv_iff
#print axioms arc_mem_space

end

end OrderedCycle
