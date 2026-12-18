import OrbitChanges
import SquareTransfer
import SquareCircuit
import SquareOrder
import SquareObjective

/-!
# Three tours on bipartite squares with one possible exception

The input has two outgoing and two incoming arcs at each vertex.
Each cut has two or more exits. Each arc is a rail, and the four
pairs from outgoing to incoming arcs give the square at a vertex.
The set of arcs that keep their color is empty or equal to the two arcs into one vertex.
-/

namespace RailBridge

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype X] [DecidableEq X] [Nontrivial X]

theorem bipartite_square_tours (p : Equiv.Perm (V × Bool))
    (h2 : TwoExits (fun i => (p.symm i).1)) (side : V → Bool)
    (hside : (∀ i, side (p.symm i).1 ≠ side i.1) ∨
      ∃ z, ∀ i, (p.symm i).1 ≠ i.1 ∧ (side (p.symm i).1 ≠ side i.1 ↔ (p.symm i).1 ≠ z))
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
  have hl (i) : (a i).1 ≠ i.1 := by
    have hx (j) : (p.symm j).1 ≠ j.1 := by
      rcases hside with h | ⟨_,h⟩
      · exact fun he' => h j (congrArg side he')
      exact (h j).1
    simpa [← hp] using (hx (a i)).symm
  have hl' (i) : (b i).1 ≠ i.1 := by rw [hb i.1 i.2]; exact hl _
  have hin (i) : (p.symm (b i)).1 = i.1 := by rw [← hp, hb i.1 i.2, a.symm_apply_apply]
  have hfour := square_boundary a b hb he hl ha
  obtain ⟨x,hx,hcost⟩ := exists_port_point r L hnodup hd hcover hL a b
    (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true)
    (by intros; ring) (fun i h => hl i (congrArg Prod.fst h))
    (fun i h => hl' i (congrArg Prod.fst h)) hfour
  have htours :
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * portValue r c L a b (fun _ => false) (fun _ => true)
              (fun _ => false) (fun _ => true) := by
    rcases hside with h | ⟨z,h⟩
    · exact square_circuit_tours a b hb r L hcover hL ha he (fun i => side i.1)
        (fun i => by simpa [hin] using (h (b i)).symm)
    · have hθ (i) : side (b i).1 ≠ side i.1 ↔ i.1 ≠ z := by
        simpa [hin] using (ne_comm.trans (h (b i)).2)
      apply square_one_transfer_tours a b hb r L hcover hL ha he hl z
      intro i
      simpa only [hθ] using even_changes b (fun j => side j.1) i
  obtain ⟨l₀,l₁,l₂,h₀,h₁,h₂,ht⟩ := htours
  refine ⟨x,hx,fun c hs => (hcost c hs).trans (directed_square_value p r L a b hp hb c),
    l₀,l₁,l₂,h₀,h₁,h₂,?_⟩
  intro c hs hz htri
  rw [hcost c hs]
  exact ht c hs hz htri

#print axioms bipartite_square_tours

end
end RailBridge
