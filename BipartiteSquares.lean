import SquareBoundary
import SquareCircuit
import SquareOrder
import SquareObjective

/-!
# Three fixed tours on a bipartite system of squares

The input has two outgoing and two incoming arcs at each vertex.
Each cut has two or more exits. Each arc is a rail, and the four
pairs from outgoing to incoming arcs give the square at a vertex.
-/

namespace RailBridge

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype X] [DecidableEq X] [Nontrivial X]

theorem bipartite_square_tours (p : Equiv.Perm (V × Bool))
    (h2 : TwoExits (fun i => (p.symm i).1)) (side : V → Bool)
    (hside : ∀ i, side (p.symm i).1 ≠ side i.1)
    (r : X) (L : V × Bool → List X)
    (hnodup : ∀ i, (L i).Nodup) (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = directedSquareValue p r L c) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  obtain ⟨a,hp,ha⟩ := square_order p h2
  let b := ((Equiv.refl V).prodCongr (Equiv.swap false true)).trans a
  have hb (v j) : b (v,j) = a (v,!j) := by cases j <;> rfl
  have heq : (fun i => (a.symm i).1) = (fun i => (p.symm i).1) := funext hp
  have he : TwoExits (fun i => (a.symm i).1) := heq.symm ▸ h2
  have hc (i) : side (a i).1 ≠ side i.1 := by
    have h := hside (a i)
    rw [← hp, a.symm_apply_apply] at h
    exact h.symm
  have hl (i) : (a i).1 ≠ i.1 := fun h => hc i (congrArg side h)
  have hθ (i) : side (b i).1 ≠ side i.1 := by
    rw [hb i.1 i.2]
    exact hc (i.1,!i.2)
  have hfour := square_boundary a b hb he hl ha
  obtain ⟨x,hx,hcost⟩ := exists_port_point r L hnodup hd hcover hL a b
    (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true)
    (by intros; ring) (fun i h => hl i (congrArg Prod.fst h))
    (fun i h => hθ i (congrArg (fun z => side z.1) h)) hfour
  obtain ⟨l₀,l₁,l₂,h₀,h₁,h₂,ht⟩ := square_circuit_tours a b hb r L hcover hL ha he
    (fun i => side i.1) hθ
  refine ⟨x,hx,fun c hs => (hcost c hs).trans (directed_square_value p r L a b hp hb c),
    l₀,l₁,l₂,h₀,h₁,h₂,?_⟩
  intro c hs hz htri
  rw [hcost c hs]
  exact ht c hs hz htri

#print axioms bipartite_square_tours

end
end RailBridge
