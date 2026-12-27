import TurnJoins.Trim
import TurnMix.Bipartite

/-!
# The two uses of a bipartite piece

Ignore the loops that represent edges of other pieces. A piece can
supply either the whole list or the list after deletion of one vertex.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

/-- A bipartite piece with only small shores below ten. Loops left
by contractions do not count as edges of the piece. -/
structure TenPiece (g : E → V × V) : Prop where
  order : 4 ≤ Fintype.card V
  cuts : Ten.CutBound g
  sides : ∃ z : V → Bool, ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2

theorem TenPiece.lists (h : TenPiece g) (hg : Quartic g)
    (hX : ∀ v, (X ∩ star g v).card = 2) :
    ∃ (J : Type) (_ : Fintype J) (m : ℕ) (x : J → live g → Bool),
      TurnList (trim g) (X.subtype fun e => (g e).1 ≠ (g e).2) m x ∧
      (∀ P, (∑ j, pairCost (trim g) (x j) P) ≤ 199*m*P.card) ∧
      (∀ P : Finset (live g), 5 ≤ P.card →
        ∑ j, pairCost (trim g) (x j) P ≤ 199*m*(P.card-4)) := by
  have hn := h.order
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,hz⟩ := h.sides
  have hg' : Quartic (trim g) := trim_quartic hg
  have hz' : ∀ e, z (trim g e).1 ≠ z (trim g e).2 := fun e => hz _ e.property
  obtain ⟨k,hk⟩ := OddRing.exists_proper hz' hg'.degree
  letI : Nonempty (Coloring (trim g)) := ⟨⟨k,hk⟩⟩
  exact core_lists hg' (trim_cut h.cuts) (bipartite_girth hg' hz' (trim_cut h.cuts) hn)
    (trim_two hX)

theorem TenPiece.full (h : TenPiece g) (hg : Quartic g)
    (hX : ∀ v, (X ∩ star g v).card = 2) : FitsTurns g X g := by
  have hn := h.order
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨J,_,m,x,ht,hp,_⟩ := h.lists hg hX
  exact FitsTurns.extend (connected_of_four_cuts hg.cuts)
    (connected_of_four_cuts (trim_quartic hg).cuts) ⟨J,inferInstance,m,x,ht,hp⟩

theorem TenPiece.open_list {a : E → Option V × Option V}
    (h : TenPiece a) (ha : Quartic a) (hX : ∀ v, (X ∩ star a v).card = 2) (r : V) :
    FitsTurns a X (interior a r) := by
  letI : Nonempty V := ⟨r⟩
  obtain ⟨J,_,m,x,ht,_,hr⟩ := h.lists ha hX
  exact FitsTurns.extend (interior_connected ha r) (interior_connected (trim_quartic ha) r)
    (ht.interior (trim_quartic ha) hr r)

#print axioms TenPiece.open_list


end
end RailBridge.FactorSwap
