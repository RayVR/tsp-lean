import LinkPairs.Monochrome
import LinkPairs.Tours
import TripleLines.Colors

/-!
# Cubic blocks and a perfect matching between them

Color zero consists of all links. Each pair of the three other
colors forms a connected factor in each block.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

/-- The three pairs of internal colors connect each block. -/
structure Blocks (g : E → V × V) (k : E → Fin 4) (l : V → I) : Prop where
  proper : Proper g k
  link : ∀ e, k e = 0 ↔ l (g e).1 ≠ l (g e).2
  pairs : ∀ i j, Joins g (color (cut k j) false) (block l i)

/-- A partition into m parts with no internal edge between parts
has at least six available links per part after the first. -/
def SixAcross (g : E → V × V) (k : E → Fin 4) (Z : Finset E) : Prop :=
  ∀ f : V → V, (∀ e, k e ≠ 0 → f (g e).1 = f (g e).2) →
    6 * ((univ.image f).card - 1) ≤ (changes g f \ Z).card

/-- Delete the internal edges of a block. Identify the vertices
in D. The graph must stay connected for each choice of block. -/
def Outside (g : E → V × V) (l : V → I) (D : Finset V) : Prop :=
  ∀ i, ∀ f : V → Bool, (∀ e ∉ inside g (block l i), f (g e).1 = f (g e).2) →
    (∀ x ∈ D, ∀ y ∈ D, f x = f y) → ∀ x y, f x = f y

/-- A block has vertices in the two parts of a cut. -/
def Mixed (l : V → I) (f : V → Bool) (i : I) : Prop :=
  ∃ x ∈ block l i, ∃ y ∈ block l i, f x ≠ f y

omit [Fintype I] in
theorem Blocks.degree (h : Blocks g k l) (v : V) : (star g v).card = 4 := by
  obtain ⟨p,hp,hh,_⟩ := h.proper v
  rw [← hh,card_image_of_injective _ hp,card_univ,Fintype.card_fin]

omit [Fintype I] [DecidableEq V] [DecidableEq E] in
theorem false_iff : e ∈ color (cut k j) false ↔ k e ≠ 0 ∧ k e ≠ j.succ := by
  simp [color,cut,pattern]

omit [Fintype I] [DecidableEq V] [DecidableEq E] in
theorem true_iff : e ∈ color (cut k j) true ↔ k e = 0 ∨ k e = j.succ := by
  simp [color,cut,pattern]

omit [Fintype I] in
theorem Blocks.constant (h : Blocks g k l) {Y : Type} [DecidableEq Y] {f : V → Y}
    (hf : ∀ e ∈ color (cut k j) false, f (g e).1 = f (g e).2)
    {x y : V} (hxy : l x = l y) : f x = f y := by
  let F (v : V) := decide (f v = f y)
  have ht := h.pairs (l y) j x (mem_block.mpr hxy) y (mem_block.mpr rfl) F
    (fun e he => by simp only [F,hf _ (mem_inter.mp he).1])
  simpa [F] using ht

omit [Fintype I] in
theorem Mixed.edge {f : V → Bool} (h : Blocks g k l)
    (hm : Mixed l f i) (j : Fin 3) :
    ∃ e ∈ inside g (block l i), e ∈ changes g f ∧ k e ≠ 0 ∧ k e ≠ j.succ := by
  obtain ⟨x,hx,y,hy,hn⟩ := hm
  by_contra! hh
  apply hn
  apply h.pairs i j x hx y hy
  intro e he
  obtain ⟨ht,hi⟩ := mem_inter.mp he
  by_contra ha
  have hp := false_iff.mp ht
  exact hp.2 (hh e hi (mem_filter.mpr ⟨mem_univ _,ha⟩) hp.1)

#print axioms Blocks.constant
#print axioms Mixed.edge

end
end RailBridge.CubicLinks
