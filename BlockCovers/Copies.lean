import BlockCovers.Choices
import BlockCovers.Sparse
import BlockCovers.Incidences

/-!
# A dense copy is induced

The full graph has degree four. Each cut with two or more cities
on each side has at least six edges. Thus a copy with 2s−3 edges on
s cities already contains every internal edge.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F V E : Type} [Fintype W] [Fintype F] [Fintype V] [Fintype E]
    [DecidableEq V] {d : F → W × W} {g : E → V × V} {S : Finset V}

/-- The graph contains a copy on the specified cities.
The edge map need only be injective. -/
def Copy (g : E → V × V) (S : Finset V) (d : F → W × W) : Prop :=
  ∃ (ι : W ≃ ↥S) (κ : F ↪ E), ∀ e,
    ((ι (d e).1).val,(ι (d e).2).val) = g (κ e) ∨
    ((ι (d e).1).val,(ι (d e).2).val) = (g (κ e)).swap

theorem Copy.full [DecidableEq E]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hw : 5 ≤ Fintype.card W) (hn : 2 * Fintype.card W ≤ Fintype.card V)
    (hf : Fintype.card F + 3 = 2 * Fintype.card W) (h : Copy g S d) :
    (border g S).card = 6 ∧ ∃ (φ : W ≃ ↥S) (ψ : F ≃ ↥(inside g S)),
      ∀ e, Prod.map φ φ (d e) = paidGraph g S (ψ e) ∨
        Prod.map φ φ (d e) = (paidGraph g S (ψ e)).swap := by
  obtain ⟨ι,κ,he⟩ := h
  have hs : Fintype.card W = S.card := (Fintype.card_congr ι).trans (Fintype.card_coe S)
  have hi (e) : κ e ∈ inside g S := by
    rcases he e with h|h
    · rw [mem_inside,← h]
      exact ⟨(ι _).property,(ι _).property⟩
    rw [mem_inside,show g (κ e) = _ from (congrArg Prod.swap h).symm]
    exact ⟨(ι _).property,(ι _).property⟩
  let u (e) : ↥(inside g S) := ⟨κ e,hi e⟩
  have hu : Function.Injective u := fun _ _ he => κ.injective (congrArg Subtype.val he)
  have he' := Fintype.card_le_of_injective u hu
  rw [Fintype.card_coe] at he'
  have hh := paid_counts hg hl S
  have hh' : 6 ≤ (border g S).card := by
    rw [card_border_boundary]
    exact h6 S (by omega) (by rw [card_compl]; omega)
  have hb : Function.Bijective u := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hu,by rw [Fintype.card_coe]; omega⟩
  refine ⟨by omega,ι,Equiv.ofBijective u hb,fun e => ?_⟩
  rcases he e with h|h
  · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h)))

#print axioms Copy.full

theorem Copy.certify [DecidableEq E] [DecidableEq F] [DecidableEq W]
    {t : Hub → W} {k m : ℕ} {T : Fin m → Fin 3 → F}
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hw : 5 ≤ Fintype.card W) (hn : 2 * Fintype.card W ≤ Fintype.card V)
    (hf : Fintype.card F + 3 = 2 * Fintype.card W) (hs : Sparse d)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4)
    (ht : Choices d t k T) (hk : 8 ≤ k) (h : Copy g S d) :
    Minimal g S ∧ Available g S := by
  obtain ⟨hb,φ,ψ,he⟩ := h.full hg hl h6 hw hn hf
  have hc : Fintype.card W = S.card := (Fintype.card_congr φ).trans (Fintype.card_coe S)
  constructor
  · refine ⟨by omega,by omega,hb,fun A ha hn' hA => ?_⟩
    have := hs.smaller he ha hn'
    have := paid_counts hg hl A
    omega
  let q : Hub ≃ ↥(border g S) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hb]; decide)
  obtain ⟨π,hπ⟩ := match_ports he hr (degree hg hl q)
  exact ⟨π.trans q,k,m,fun i => ψ ∘ T i,hk,carry_choices he hπ ht⟩

#print axioms Copy.certify

end
end RailBridge.SixBlock.Cover
