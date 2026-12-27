import LinkPairs.Lift
import LinkPairs.Parallel
import LinkPairs.Walks

/-!
# Twelve walks on a network of blocks

In the quotient, use two disjoint spanning sets of links. Each
selected link must have a parallel link of a different color.
The other links and six internal edges in each block can omit repairs.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

theorem colored_turns [Nonempty V] (hg : Quartic g) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) (hk : Proper g k)
    (hz : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    {A B : Finset E} (ha : Connected (Prod.map l l ∘ g) A)
    (hb : Connected (Prod.map l l ∘ g) B)
    (h : OtherColor (Prod.map l l ∘ g) k A) (h' : OtherColor (Prod.map l l ∘ g) k B)
    (hd : Disjoint A B) (hu : Disjoint (A ∪ B) Z) :
    TwelveTurns g Z :=
  twelve_turns hg hk (proper_lift hg hl hs hk hz (fun P _ => h.twice h' ha hb hd hu P))

#print axioms colored_turns

end
end RailBridge.SixBlock
