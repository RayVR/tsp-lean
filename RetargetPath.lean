import ParityMetric

/-!
# Parity paths between two connected vertices

If an edge family connects two vertices, a subset of edges has parity boundary equal to those
two vertices.
If you add one copy of each selected edge to a connected multigraph, the parity changes at
only those two endpoints.
Each edge then has one or two copies.
-/

namespace RailBridge

open Finset

/-- Select a subset `S` with parity boundary `f a + f b` when `g` connects `a` and `b`. -/
theorem retarget_path {V E : Type} [Fintype E] [DecidableEq E] (g : E → V × V) (a b : V)
    (hconn : ∀ f : V → Bool, (∀ e, f (g e).1 = f (g e).2) → f a = f b) :
    ∃ S : Finset E, ∀ f : V → ZMod 2, (∑ e ∈ S, (f (g e).1 + f (g e).2)) = f a + f b := by
  classical
  obtain ⟨P, hP⟩ := boundary_exists g a b hconn
  refine ⟨univ.filter (fun e => P e = 1), fun f => ?_⟩
  rw [sum_filter, ← hP f]
  refine sum_congr rfl fun e _ => ?_
  have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hbit (P e) with h | h <;> simp [h]

#print axioms retarget_path

end RailBridge
