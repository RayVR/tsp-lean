import VisitChildren
import ReserveOmission
import TripleQuotient

/-!
# One path at a time through a hierarchy of cuts

Each child can accept the assigned pattern or all six pairs.
The internal edges of the child can depend on the second request.
The parent can pass the same guarantee to its own parent.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {U D : I → Type} [∀ i, Fintype (D i)]
    {c : ∀ i, Fin 4 → U i} {G : ∀ i, D i → U i × U i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {p : Pattern}

/-- The parent fixes one row of the quotient. Each child supplies three
rows after it receives the parities of the second row. -/
theorem Prescribes.join {M : B → ℕ}
    (h : Prescribes (lower e) (Prod.fst ∘ u) p M)
    (hu : Function.Bijective (pinList u e)) (q : I → Pattern)
    (hp : ∀ j, parity (q (u j).1) (u j).2 = parity p j)
    (hq : ∀ b, (parity (q (e b).1.1) (e b).1.2).toNat = M b ∧
      (parity (q (e b).2.1) (e b).2.2).toNat = M b)
    (hs : ∀ i, Starts (G i) (c i) (q i) ∨
      (Nontrivial I ∧ ∀ t : Pattern, t.1 < 3 → Starts (G i) (c i) t)) :
    Starts (join G c e) (locate c ∘ u) p := by
  intro f hf
  obtain ⟨r,W,v,ht,h₀,hw,hc,he,hp',he'⟩ := h.pins hu q hp hq f hf
  refine join_rows hu (v := fun i => layout (q i) (v i) false) r
    W ht ?_ hw hc hp' he'
  intro i
  rcases hs i with h|⟨hn,h⟩
  · exact h _ (he i)
  haveI := hn
  rcases child_pair hq h₀ hw hc he he' i with hh|⟨t,ht,hv⟩
  · exact h _ hh _ (he i)
  change FillsThree (G i) (c i) (layout (q i) (v i) false)
  rw [hv]
  exact (h t ht).swapped _

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V}
    {T : Finset V} {P : Finpartition T}

/-- An actual partition into shores can use one prescribed first walk.
The choices for different parent pairs need no common edge partition. -/
theorem Starts.split [DecidableEq E] (r : Fin 4 ≃ ↥(rim g T))
    (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) (σ : Equiv.Perm (Fin 4))
    {L : Finset ↥(between g P)}
    (h : Prescribes (lower (partLink d)) (Prod.fst ∘ (parentEnd r d ∘ σ)) p
      (fun e => (decide (e ∈ L)).toNat))
    (q : P.parts → Pattern)
    (hp : ∀ j, parity (q (parentEnd r d (σ j)).1) (parentEnd r d (σ j)).2 = parity p j)
    (hq : ∀ b, (parity (q (partLink d b).1.1) (partLink d b).1.2) = decide (b ∈ L) ∧
      (parity (q (partLink d b).2.1) (partLink d b).2.2) = decide (b ∈ L))
    (hs : ∀ i : P.parts, Starts (core g i) (near g i ∘ d i) (q i) ∨
      (Nontrivial ↥P.parts ∧ ∀ t : Pattern, t.1 < 3 → Starts (core g i) (near g i ∘ d i) t)) :
    Starts (core g T) (near g T ∘ σ.trans r) p := by
  have hj := h.join (pinList_perm (part_pins r d) σ) q hp (fun b =>
    ⟨congrArg Bool.toNat (hq b).1,congrArg Bool.toNat (hq b).2⟩) hs
  intro f hf
  obtain ⟨t,W,ht,hl,hw⟩ := hj f hf
  let β := Equiv.ofBijective _ (assembled g P)
  exact ⟨t,fun i => W i ∘ β.symm,ht,fun e => hl (β.symm e),
    fun i => (hw i).transfer (mergeVertices P) (merge_onto P) β
      (fun j => at_parent r d (σ j)) (at_edge d)⟩

#print axioms Prescribes.join
#print axioms Starts.split

end
end CutParityLaw.Six
