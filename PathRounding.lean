import PathHierarchy
import RealTourExchange

/-!
A bound for the path Held–Karp relaxation also applies to each hierarchy.
The projection has the same cost with one term for each unordered edge.
-/

namespace PathSystems
open StandardSA TSPRealTours

variable {V : Type} [Fintype V] [LinearOrder V]
  {r t : ℕ} {e : Edge V} {y : Finset (Edge V) → ℝ}

/-- The singleton coordinates satisfy the path linear program. -/
theorem SOS.heldKarp (hr : 1 ≤ r) (hy : SOS e r y) :
    HeldKarp e (fun a => y {a}) := by
  obtain ⟨z,hz,hp⟩ := exists_sa hr hy
  have heq : (fun a => y {a}) = fun a => z {a} := by
    funext a
    have h := congrFun (congrFun hp a.1.1) a.1.2
    simpa only [projection,value,dif_pos a.2,LiteralLifting.eval] using h.symm
  rw [heq]
  exact hz.heldKarp

/-- A path with the specified endpoints and an upper bound on its cost. -/
def pathAtMost (e : Edge V) (c : V → V → ℝ) (b : ℝ) : Prop :=
  ∃ l, (e.1.1 :: (l ++ [e.1.2])).Nodup ∧
    (∀ v, v ∈ e.1.1 :: (l ++ [e.1.2])) ∧ pathCost c e.1.1 l e.1.2 ≤ b

/-- The factor for the linear program also applies to each hierarchy. -/
theorem transfer {c : V → V → ℝ} (hs : ∀ i j, c i j = c j i) {α : ℝ}
    (h : ∀ x, HeldKarp e x → pathAtMost e c (α * ∑ a : Edge V, c a.1.1 a.1.2 * x a))
    (hy : SA e t y ∨ (1 ≤ r ∧ SOS e r y)) :
    pathAtMost e c (α * objective c (projection y)) := by
  rw [unordered_objective c hs]
  apply h (fun a => y {a})
  exact hy.elim SA.heldKarp (fun hr => hr.2.heldKarp hr.1)

#print axioms SOS.heldKarp
#print axioms transfer

end PathSystems
