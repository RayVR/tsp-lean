import SixTreeCycles
import TripleJoin

/-!
# One path decomposition at internal cuts

When every child allows a triangle, a quotient with an odd number
of children needs no other condition on those children.
A singleton child permits either parity for the number of children.
-/

namespace CutParityLaw.Six

open Finset RailBridge FractionalCuts
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V}
    {T : Finset V} {P : Finpartition T}

theorem Ordered.triangles (h : Ordered g T) : TrianglesAt g T :=
  let ⟨r,hr⟩ := h
  ⟨r,hr.top.three⟩

private theorem one (hl : ∀ e, (g e).1 ≠ (g e).2) (h : T.card = 1)
    (r : Fin 4 ≃ ↥(rim g T)) (k : Fin 4) :
    TripleRows (core g T) (near g T ∘ r) 0 k := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp h
  exact fun p _ f hf _ _ => (Accepts.one hl v r p f hf).three

theorem TripleRows.assemble (r : Fin 4 ≃ ↥(rim g T))
    (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) (σ : Equiv.Perm (Fin 4))
    {t : 𝔽} {k : Fin 4}
    (h : TripleRows (join (fun i : P.parts => core g i) (fun i => near g i ∘ d i) (partLink d))
      (locate (fun i : P.parts => near g i ∘ d i) ∘ (parentEnd r d ∘ σ)) t k) :
    TripleRows (core g T) (near g T ∘ σ.trans r) t k := by
  intro p hp f hf ht hd s
  obtain ⟨q,W,hr,hl,hw⟩ := h p hp f hf ht hd s
  let β := Equiv.ofBijective _ (assembled g P)
  exact ⟨q,fun i => W i ∘ β.symm,hr,fun e => hl (β.symm e),
    fun i => (hw i).transfer (mergeVertices P) (merge_onto P) β
      (fun j => at_parent r d (σ j)) (at_edge d)⟩

/-- Each aligned edge of the hierarchy can transmit a zero turn.
The bits at all other children can be one. -/
theorem TripleRows.split [DecidableEq E] (r : Fin 4 ≃ ↥(rim g T))
    (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) (σ : Equiv.Perm (Fin 4))
    (A : PathPair (parentEnd r d ∘ σ) (partLink d)) (z : P.parts → 𝔽)
    (hc : ∀ i : P.parts, TripleRows (core g i) (near g i ∘ d i) (z i) (A.child i).1) :
    TripleRows (core g T) (near g T ∘ σ.trans r) (∑ i, z i) A.root.1 :=
  (join_triples A (pinList_perm (part_pins r d) σ) z hc).assemble r d σ

variable [Fintype V]

/-- One decomposition suffices at any depth with an odd number of children
or a singleton child. All other children need only the triangle property. -/
theorem TrianglesAt.split (P : Finpartition T) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : SubtourFeasible (graphPoint 4 g)) (hT : IsTightCut (graphPoint 4 g) T)
    (hn : 2 ≤ P.parts.card) (hc : ∀ i : P.parts, TrianglesAt g i)
    (h : Odd P.parts.card ∨ ∃ w : P.parts, w.val.card = 1)
    {B : Type} [Fintype B] [DecidableEq B] {u : Fin 4 → P.parts × Fin 4}
    {e : B → (P.parts × Fin 4) × (P.parts × Fin 4)} (A : PathPair u e)
    (hq : QuotientCuts (graphPoint 4 g) P u e)
    (hu : Function.Bijective (pinList u e)) (hr : RegularShore (lower e) (Prod.fst ∘ u)) :
    TrianglesAt g T := by
  classical
  let r : Fin 4 ≃ ↥(rim g T) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,(graph_tight g T).mp hT.2.2])
  unfold TrianglesAt at hc
  choose d hd using hc
  rw [← Fintype.card_coe] at hn
  obtain ⟨σ,hσ⟩ := transfer_paths hn hq hu hr (quotient_cuts_of_part g P r d)
    (part_pins r d) (splits P hx hT r d)
  obtain ⟨C,_⟩ := hσ A
  refine ⟨σ.trans r,TripleRows.assemble r d σ ?_⟩
  have hp := pinList_perm (part_pins r d) σ
  rcases h with ho|⟨w,hw⟩
  · exact odd_children C hp (by rwa [Fintype.card_coe]) hd
  exact (free_child C hp hd w (one hl hw (d w) _) 1).change _

#print axioms TripleRows.split
#print axioms TrianglesAt.split

end
end CutParityLaw.Six
