import SixTreeBinary
import TightMerges

/-!
# Recursive path decompositions on the given half-integral graph

Work with the actual ends of each edge copy. A separate realization
of the quotient cut table can supply the two decompositions.
No condition restricts the orders at the children.
-/

namespace CutParityLaw.Six

open Finset RailBridge FractionalCuts
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V}
    {T : Finset V} {P : Finpartition T}

/-- One order works for all required inputs at the boundary of a tight set. -/
def Ordered (g : E → V × V) (T : Finset V) : Prop :=
  ∃ r : Fin 4 ≃ ↥(rim g T), Flexible (core g T) (near g T ∘ r)

theorem Accepts.one (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V)
    (r : Fin 4 ≃ ↥(rim g {v})) (p : Pattern) (f : Fin 4 → Bool)
    (hf : (∑ j, PathPair.bit (f j)) = 0) :
    Accepts (core g {v}) (near g {v} ∘ r) p f := by
  have h0 : body g {v} = ∅ := by
    ext e
    simp only [mem_body,mem_singleton,Finset.not_mem_empty,iff_false]
    exact fun he => hl e (he.1.trans he.2.symm)
  let d : Empty ≃ ↥(body g {v}) := Fintype.equivOfCardEq (by simp [h0])
  let a : Unit → ↥({v} : Finset V) := fun _ => ⟨v,mem_singleton_self v⟩
  have hh (u : ↥({v} : Finset V)) : a () = u := Subtype.ext (mem_singleton.mp u.property).symm
  exact (singleton p f hf).transfer a (fun u => ⟨(),hh u⟩) d (fun _ => hh _) (fun e => e.elim)

theorem Ordered.one (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V)
    (h : (rim g {v}).card = 4) : Ordered g {v} := by
  let r : Fin 4 ≃ ↥(rim g {v}) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,h])
  exact ⟨r,fun p _ f hf _ => Accepts.one hl v r p f hf⟩

variable [Fintype V]

theorem splits (P : Finpartition T) (hx : SubtourFeasible (graphPoint 4 g))
    (hT : IsTightCut (graphPoint 4 g) T)
    (r : Fin 4 ≃ ↥(rim g T)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) :
    RegularShore (lower (partLink d)) (Prod.fst ∘ parentEnd r d) := by
  apply part_regular r P
  · intro A hsub hne
    have hA : A ≠ univ := fun h => hT.2.1 (subset_antisymm (subset_univ T) (h ▸ hsub))
    have h := hx.subtour A hne hA
    rw [graphPoint_cut,← rim_card] at h
    norm_num at h
    exact_mod_cast (show (4 : ℝ) ≤ (rim g A).card by linarith)
  intro A hA
  have he := Fintype.card_congr (d ⟨A,hA⟩)
  rw [Fintype.card_fin,Fintype.card_coe] at he
  exact he.symm

private theorem divisions [DecidableEq E] (P : Finpartition T) (hx : SubtourFeasible (graphPoint 4 g))
    (hT : IsTightCut (graphPoint 4 g) T) (hn : 2 ≤ P.parts.card)
    (hd : P.parts.card = 2 ∨ PathQuotient (graphPoint 4 g) P)
    (r : Fin 4 ≃ ↥(rim g T)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (A D : PathPair (parentEnd r d ∘ σ) (partLink d)),
      A.root.1 = 0 ∧ D.root.1 = 1 := by
  classical
  have hu := part_pins r d
  have hr := splits P hx hT r d
  rcases hd with htwo|⟨B,_,_,u,e,hq,hv,hreg,A,D,hne⟩
  · exact binary (by rw [Fintype.card_coe]; exact htwo) hu hr.loopless
  rw [← Fintype.card_coe] at hn
  obtain ⟨σ,hσ⟩ := transfer_paths hn hq hv hreg (quotient_cuts_of_part g P r d) hu hr
  obtain ⟨C,hC⟩ := hσ A
  obtain ⟨F,hF⟩ := hσ D
  obtain ⟨τ,h₁,h₂⟩ := PathPair.sort_pairs C.root F.root C.pair F.pair (by rwa [hC,hF])
  exact ⟨τ.trans σ,C.permute τ (0,C.root.2) (by decide : (0 : Fin 4) < 3) h₁,
    F.permute τ (1,F.root.2) (by decide : (1 : Fin 4) < 3) h₂,rfl,rfl⟩

/-- A binary split or any quotient with two root divisions preserves all six rows. -/
theorem Ordered.split (P : Finpartition T) (hx : SubtourFeasible (graphPoint 4 g))
    (hT : IsTightCut (graphPoint 4 g) T) (hn : 2 ≤ P.parts.card)
    (hd : P.parts.card = 2 ∨ PathQuotient (graphPoint 4 g) P)
    (hc : ∀ i : P.parts, Ordered g i) : Ordered g T := by
  classical
  let r : Fin 4 ≃ ↥(rim g T) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,(graph_tight g T).mp hT.2.2])
  unfold Ordered at hc
  choose d h using hc
  obtain ⟨σ,A,D,hA,hD⟩ := divisions P hx hT hn hd r d
  rw [← Fintype.card_coe] at hn
  have hs := substitute A D hA hD (pinList_perm (part_pins r d) σ) hn h
  refine ⟨σ.trans r,fun p hp f hf ht => ?_⟩
  exact (hs p hp f hf ht).transfer (mergeVertices P) (merge_onto P)
    (Equiv.ofBijective _ (assembled g P)) (fun j => at_parent r d (σ j)) (at_edge d)

/-- One root division suffices for the last split. -/
theorem top_of_quotient (P : Finpartition T) (hx : SubtourFeasible (graphPoint 4 g))
    (hT : IsTightCut (graphPoint 4 g) T) (hn : 2 ≤ P.parts.card)
    (hc : ∀ i : P.parts, Ordered g i)
    {B : Type} [Fintype B] [DecidableEq B] {u : Fin 4 → P.parts × Fin 4}
    {e : B → (P.parts × Fin 4) × (P.parts × Fin 4)} (A : PathPair u e)
    (hq : QuotientCuts (graphPoint 4 g) P u e)
    (hu : Function.Bijective (pinList u e)) (hr : RegularShore (lower e) (Prod.fst ∘ u)) :
    ∃ r : Fin 4 ≃ ↥(rim g T), Top (core g T) (near g T ∘ r) := by
  classical
  let r : Fin 4 ≃ ↥(rim g T) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,(graph_tight g T).mp hT.2.2])
  unfold Ordered at hc
  choose d h using hc
  rw [← Fintype.card_coe] at hn
  obtain ⟨σ,hσ⟩ := transfer_paths hn hq hu hr (quotient_cuts_of_part g P r d)
    (part_pins r d) (splits P hx hT r d)
  obtain ⟨C,_⟩ := hσ A
  obtain ⟨p,hp,hs⟩ := top_of_paths C (pinList_perm (part_pins r d) σ) hn h
  refine ⟨σ.trans r,p,hp,fun q hq hf ht => ?_⟩
  exact (hs q hq hf ht).transfer (mergeVertices P) (merge_onto P)
    (Equiv.ofBijective _ (assembled g P)) (fun j => at_parent r d (σ j)) (at_edge d)

#print axioms Ordered.split
#print axioms top_of_quotient

end
end CutParityLaw.Six
