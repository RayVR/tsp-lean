import LinkOrder.Earlier

/-!
# One coloring for every request in a binary construction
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

theorem CanPay.walks [Nonempty V] {L : Finset I}
    (h : CanPay (Prod.map l l ∘ g) (portClass g l z) Z univ L)
    (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6) :
    TwelveTurns g Z := by
  obtain ⟨_,T,ht,hc⟩ := h
  let D i := if i ∈ L then T i else ∅
  have hr (i) : Request (Prod.map l l ∘ g) (portClass g l z) i (D i) := by
    by_cases he : i ∈ L
    · simpa [D,he] using ht i he
    simp [Request,D,he]
  obtain ⟨k,hk,hm⟩ := request_coloring hg hz (fun i => (hs i).join) hr
  have hb : LabelBudget (Prod.map l l ∘ g) univ k Z :=
    hc k fun i he => by simpa [D,he] using hm i
  haveI : Nonempty I := Nonempty.map l inferInstance
  have hq := quotient_connected hl (connected_of_four_cuts hg.cuts)
  exact twelve_turns hg hk (proper_lift hg hl hs hk hi fun P _ => hb.rank hq P)

/-- Start from any one block. A new block needs two available links
to earlier blocks and two links with ends in the same class.
These pairs may overlap or agree. -/
theorem ordered_links [Nonempty V] (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hl : Function.Surjective l) (hs : ∀ i, Separated g (block l i))
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6) (r : I)
    (h : Grows (Prod.map l l ∘ g) (portClass g l z) Z {r}) : TwelveTurns g Z := by
  obtain ⟨W,hw⟩ := (CanPay.single _ _ _ r).grow h
  exact hw.walks hg hz hl hs hi

#print axioms CanPay.walks
#print axioms ordered_links

end
end RailBridge.SixBlock
