import RotationSquares

/-!
# Two directed Hamiltonian cycles in arbitrary orders

Each vertex has one outgoing arc of each cycle.
The direct pair joins each outgoing arc to its predecessor on the same cycle.
Two distinct squares suffice for the three connected sets.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts

noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X)
    (hnodup : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)

include hnodup hdisj hcover hL in
theorem two_order_square_tours (a : Equiv.Perm (V × Bool))
    (ha : ∀ i j, a.SameCycle i j ↔ i.2 = j.2) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = directedSquareValue a r L c) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  obtain ⟨u,v,hne⟩ := exists_pair_ne V
  let w : Fin 3 → V := fun t => if t = 0 then u else v
  let color : Bool → Fin 3 := fun b => if b then 1 else 0
  refine rotation_square_tours Prod.snd a ha color (fun _ => by change (0 : Fin 3) ≠ 1; decide)
    r L hnodup hdisj hcover hL (fun t => {w t}) ?_ ?_
  · intro t f hf i j
    have he : f false = f true := hf (w t) (mem_singleton_self _)
    cases i <;> cases j <;> simp [he]
  intro x
  by_cases h : x = u
  · exact ⟨1, by simp [w,h,hne]⟩
  exact ⟨0, by simp [w,h]⟩

#print axioms two_order_square_tours

end
end RailBridge
