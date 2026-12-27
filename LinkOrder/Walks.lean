import LinkOrder.Network
import LinkOrder.Core
import LinkPairs.Tours

/-!
# A dense subgraph with further blocks in any order that meets the link test

Each new block can use two links to different earlier blocks.
Links of the initial subgraph can have the same pair of ends.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}
variable {p : V → E → Bool} {U W : Finset V} {T : V → Finset E}

variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {d : E → J × J} {u : J → I}

/-- All positions of the initial region can make a request.
Only the added blocks need further requests. -/
theorem core_growth [Nonempty V] (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hl : Function.Surjective l) (hs : ∀ i, Separated g (block l i))
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    (hc : LinkCuts d Z) (hu : Function.Injective u)
    (he : ∀ e, (d e).1 ≠ (d e).2 → Prod.map l l (g e) = Prod.map u u (d e))
    (h : Grows (Prod.map l l ∘ g) (portClass g l z) Z (univ.image u)) :
    TwelveTurns g Z := by
  have hw := CanPay.core (g := Prod.map l l ∘ g) hc hu he (portClass g l z)
  obtain ⟨W,hW⟩ := hw.grow h
  exact hW.walks hg hz hl hs hi

/-- Join two regions with arbitrary, disjoint choices of requests.
The six available links can use any ends of the two regions. -/
theorem six_link_join [Nonempty V] (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hl : Function.Surjective l) (hs : ∀ i, Separated g (block l i))
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    {S L R : Finset I} (h₁ : CanPay (Prod.map l l ∘ g) (portClass g l z) Z S L)
    (h₂ : CanPay (Prod.map l l ∘ g) (portClass g l z) Z Sᶜ R)
    (hc : 6 ≤ (border (Prod.map l l ∘ g) S \ Z).card) :
    TwelveTurns g Z := by
  have hh : across (Prod.map l l ∘ g) (S ∪ Sᶜ) S = border (Prod.map l l ∘ g) S := by
    ext
    simp [mem_across,mem_border]
  have hw := h₁.six h₂ disjoint_compl_right (by rw [hh]; exact hc)
  rw [union_compl] at hw
  exact hw.walks hg hz hl hs hi

#print axioms core_growth
#print axioms six_link_join

end
end RailBridge.SixBlock
