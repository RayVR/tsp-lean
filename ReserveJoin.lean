import ReservePins
import ReserveOmission
import TripleQuotient

/-!
# One path at a time through a hierarchy of cuts

Each child must accept the first pair that the parent assigns to it.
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
theorem Ready.join {w : B → ℝ} {M : B → ℕ}
    (h : Ready (lower e) (Prod.fst ∘ u) p M w)
    (hu : Function.Bijective (pinList u e)) (q : I → Pattern)
    (hp : ∀ j, parity (q (u j).1) (u j).2 = parity p j)
    (hq : ∀ b, (parity (q (e b).1.1) (e b).1.2).toNat = M b ∧
      (parity (q (e b).2.1) (e b).2.2).toNat = M b)
    (hs : ∀ i, Starts (G i) (c i) (q i)) :
    Starts (join G c e) (locate c ∘ u) p := by
  intro f hf
  obtain ⟨H,R,hr,rfl,_⟩ := h
  obtain ⟨r,J,v,ht,_,hj,hc,he,hp',he'⟩ := hr.pins hu q hp hq f hf
  refine join_rows hu (v := fun i => layout (q i) (v i) false) r
    (fun x => H x + J x) ht (fun i => hs i _ (he i)) ?_ hc hp' he'
  intro b
  simp only [Pi.add_apply,sum_add_distrib,hj,hr.loads]

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V}
    {T : Finset V} {P : Finpartition T}

/-- An actual partition into shores can use a single path across its parts.
The choices for different parent pairs need no common edge partition. -/
theorem Starts.split [DecidableEq E] (r : Fin 4 ≃ ↥(rim g T))
    (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) (σ : Equiv.Perm (Fin 4))
    (hr : RegularShore (lower (partLink d)) (Prod.fst ∘ (parentEnd r d ∘ σ)))
    (hpair : p.1 < 3)
    {L : Finset _}
    (hL : Fills (lower (partLink d)) (Prod.fst ∘ (parentEnd r d ∘ σ)) p
      (fun e => (decide (e ∈ L)).toNat))
    (hc : LeavesTwo (lower (partLink d)) (Prod.fst ∘ (parentEnd r d ∘ σ)) L p 6)
    (q : P.parts → Pattern)
    (hp : ∀ j, parity (q (parentEnd r d (σ j)).1) (parentEnd r d (σ j)).2 = parity p j)
    (hq : ∀ b, (parity (q (partLink d b).1.1) (partLink d b).1.2) = decide (b ∈ L) ∧
      (parity (q (partLink d b).2.1) (partLink d b).2.2) = decide (b ∈ L))
    (hs : ∀ i : P.parts, Starts (core g i) (near g i ∘ d i) (q i)) :
    Starts (core g T) (near g T ∘ σ.trans r) p := by
  have h := (hc.unpriced (path_connected hL) hr hpair).first_row hL
  have hj := h.join (pinList_perm (part_pins r d) σ) q hp (fun b =>
    ⟨congrArg Bool.toNat (hq b).1,congrArg Bool.toNat (hq b).2⟩) hs
  intro f hf
  obtain ⟨t,W,ht,hl,hw⟩ := hj f hf
  let β := Equiv.ofBijective _ (assembled g P)
  exact ⟨t,fun i => W i ∘ β.symm,ht,fun e => hl (β.symm e),
    fun i => (hw i).transfer (mergeVertices P) (merge_onto P) β
      (fun j => at_parent r d (σ j)) (at_edge d)⟩

#print axioms Ready.join
#print axioms Starts.split

end
end CutParityLaw.Six
