import RailContraction
import UniformLift

namespace RailBridge.Join

open CutObjectives
open FractionalCuts
open RailBridge.Subdivision

/-- An exact cost projection preserves the number of walks. -/
theorem walk_contract_of_cost {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {x : V → V → ℝ} {y : W → W → ℝ}
    (hx : SubtourFeasible x) (hy : SubtourFeasible y) (p : W → V)
    (hp : Function.Surjective p)
    (hcost : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      objective (fun i j => c (p i) (p j)) y = objective c x)
    {m : ℕ} {C : ℝ} (hw : WalkPacking y m C) : WalkPacking x m C := by
  have hpush : pushTable p y = x := by
    funext u v
    by_cases huv : u = v
    · subst v
      simp [pushTable, hx.diag_zero]
    have hd : ∀ w, edgeInd u v w w = 0 := edgeInd_diag_zero huv
    have heq : objective (edgeInd u v) (pushTable p y) =
        objective (edgeInd u v) x := by
      rw [objective_pushTable p (edgeInd u v) hd y]
      exact hcost (edgeInd u v) (edgeInd_symm u v) hd
    rw [objective_edge_value (pushTable_symm p y hy.symm) u v,
      objective_edge_value hx.symm u v] at heq
    exact heq
  rw [← hpush]
  exact walkBudget_push p hp hw

/-- This reduction applies to all positive denominators. -/
theorem uniform_walk_lift {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ}
    (hx : SubtourFeasible x) (h : ℕ) (hh : 0 < h)
    (hden : ∀ i j, ∃ m : ℕ, (h : ℝ) * x i j = (m : ℝ)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (p : W → V)
      (y : W → W → ℝ) (z : W → Bool),
      Fintype.card W = Fintype.card V * 2 * (4 * h - 1) ∧
      3 ≤ Fintype.card W ∧ Function.Surjective p ∧
      SubtourFeasible y ∧
      (∀ i j, y i j = 0 ∨ y i j = 1 / (h : ℝ)) ∧
      (∀ i j, z i = z j → y i j = 0) ∧
      ∀ k, WalkBudget y k → WalkBudget x k := by
  have hv : 0 < Fintype.card V := by omega
  letI : Nonempty V := Fintype.card_pos_iff.mp hv
  obtain ⟨W, hW, dW, p, y, z, hcard, hp, hy, hhalf, hz, hcost⟩ :=
    uniform_lift hx h hh hden
  letI : Fintype W := hW
  letI : DecidableEq W := dW
  exact ⟨W,hW,dW,p,y,z,hcard,hn.trans (Fintype.card_le_of_surjective p hp),hp,hy,
    hhalf,hz,fun _ => walk_contract_of_cost hx hy p hp hcost⟩

#print axioms uniform_walk_lift

end RailBridge.Join
