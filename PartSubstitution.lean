import PartPins
import ConnectorTransport
import TerminalSubstitution

/-!
# Assembly on the vertices of a shore

Each port specifies one end of an edge.
A connector gives an ordered shore on the union of the parts.
One rule at `corner 0` gives a terminal bound on the union of the parts.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

variable (r : Fin 4 ≃ ↥(rim g S)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i))

private theorem at_socket (i : P.parts) (e : E) (h : e ∈ rim g i) :
    (mergeVertices P
      (locate (fun i : P.parts => near g i ∘ d i) (socket d i e h))).val =
      (near g i ⟨e, h⟩).val := by
  simp only [locate, socket, mergeVertices, Function.comp_apply, Equiv.apply_symm_apply]

private theorem at_parent (j : Fin 4) :
    mergeVertices P (locate (fun i : P.parts => near g i ∘ d i) (parentEnd r d j)) =
      near g S (r j) := by
  apply Subtype.ext
  rw [parentEnd, at_socket]
  have hv := cell_mem P (near g S (r j))
  have hr := (mem_rim _).mp (r j).property
  by_cases h₁ : (g (r j)).1 ∈ S
  · have hx := near_left (r j) h₁
    rw [hx] at hv ⊢
    exact near_left _ hv
  have h₂ : (g (r j)).2 ∈ S := by tauto
  have hx := near_right (r j) h₂
  rw [hx] at hv ⊢
  exact near_right _ hv

private theorem at_link (b : ↥(between g P)) :
    let q := locate (fun i : P.parts => near g i ∘ d i)
    (mergeVertices P (q (partLink d b).1)).val = (g b).1 ∧
    (mergeVertices P (q (partLink d b).2)).val = (g b).2 := by
  dsimp only [partLink]
  rw [at_socket, at_socket]
  exact ⟨near_left _ (cell_mem P (core g S (assembly g P (.inr b))).1),
    near_right _ (cell_mem P (core g S (assembly g P (.inr b))).2)⟩

private theorem at_edge (e : (Σ i : P.parts, ↥(body g i)) ⊕ ↥(between g P)) :
    let j := join (fun i : P.parts => core g i) (fun i : P.parts => near g i ∘ d i) (partLink d)
    ((core g S (Equiv.ofBijective _ (assembled g P) e)).1 = mergeVertices P (j e).1 ∧
      (core g S (Equiv.ofBijective _ (assembled g P) e)).2 = mergeVertices P (j e).2) ∨
    ((core g S (Equiv.ofBijective _ (assembled g P) e)).1 = mergeVertices P (j e).2 ∧
      (core g S (Equiv.ofBijective _ (assembled g P) e)).2 = mergeVertices P (j e).1) := by
  rcases e with ⟨i, x⟩ | b
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨h₁, h₂⟩ := at_link d b
    exact Or.inl ⟨Subtype.ext h₁.symm, Subtype.ext h₂.symm⟩

/-- Assemble an ordered shore from shore parts and a connector. -/
theorem ordered_of_connector
    (hs : ∀ i : P.parts, Shore (core g i) (near g i ∘ d i))
    (σ : Equiv.Perm (Fin 4))
    (hc : Connector (parentEnd r d ∘ σ) (partLink d)) :
    OrderedShore g S :=
  ⟨σ.trans r, (hc.substitute hs).transfer (mergeVertices P) (merge_onto P)
    (Equiv.ofBijective _ (assembled g P)) (fun j => at_parent r d (σ j)) (at_edge d)⟩

/-- Assemble a terminal bound from shore parts and one rule at `corner 0`. -/
theorem terminal_of_rule
    (hs : ∀ i : P.parts, Shore (core g i) (near g i ∘ d i))
    (σ : Equiv.Perm (Fin 4))
    (hr : HasRule (parentEnd r d ∘ σ) (partLink d) 0) :
    ∃ q : Fin 4 ≃ ↥(rim g S), Terminal (core g S) (near g S ∘ q) := by
  obtain ⟨_, _, _, _, _, _, h⟩ := hr
  exact ⟨σ.trans r, (h.terminal hs).transfer (mergeVertices P) (merge_onto P)
    (Equiv.ofBijective _ (assembled g P)) (fun j => at_parent r d (σ j)) (at_edge d)⟩

#print axioms ordered_of_connector
#print axioms terminal_of_rule

end
end CutParityLaw
