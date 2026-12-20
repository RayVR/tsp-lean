import AssemblyPiece
import OpenPairPrice
import TriangleColorPrice
import RationalSplitCover

/-!
# A triangle core with two free terminals

Open the label of one edge of the cubic graph.
The two triangles at its ends each retain one edge with no repair allowance.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.TwoPort RailBridge.Subdivision

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- The four incident edges pay for access to the two terminals. -/
theorem triangle_open_prices
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h2 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (r : I) :
    OpenPrices R r (remoteDarts R r ∪ rootEdges R r) := by
  letI : Nonempty I := ⟨r⟩
  obtain ⟨k, hk, D, hd, hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut htri h2 le_rfl) htri
  apply open_prices hR
  · intro p hp
    obtain ⟨h₁, h₂, _⟩ := (mem_filter.mp hp).2
    exact ⟨h₁, h₂⟩
  · exact triangle_color_price hR htri h2 hk hd hfreq r

/-- Each opposite edge of the two root triangles keeps its full allowance. -/
theorem opposite_free (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (r : I) (t : Bool) : R (r,t) ∉ remoteDarts R r ∪ rootEdges R r := by
  have h₁ : (R (r,t)).1 ≠ r := (hR (r,t)).symm
  have h₂ : (R (R (r,t))).1 ≠ r := by simpa [htri] using hR (R (R (r,t)))
  simp [remoteDarts, rootEdges, htri, h₁, h₂]

/-- Each other label can have a different piece. The new shore is again a piece. -/
theorem triangle_piece
    {V E : I → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {P : Equiv.Perm (Option I × Bool)} {g : ∀ i, E i → V i × V i}
    {a : ∀ i, Bool → V i} {B : ∀ i, Finset (E i)}
    (hp : ∀ p, p.1 ≠ (P p).1)
    (htri : ∀ p, P (P (P p)) = p)
    (h2 : ∀ f : Option I × Bool → Bool, (∀ p, f (P p) = f p) →
      PathSubtour.Nonconstant f →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hc : ∀ i, Piece (g i) (a i) (B i)) :
    Piece (assembly P g a) Sum.inl (combined (remoteDarts P none ∪ rootEdges P none) B) :=
  assembly_piece (triangle_open_prices hp htri h2 none) hc

#print axioms triangle_piece
#print axioms triangle_open_prices
#print axioms opposite_free

end CutParityLaw.Triangles
