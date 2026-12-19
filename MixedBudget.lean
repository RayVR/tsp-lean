import MixedCounts
import ChordCover

/-!
# Walk budgets for mixed square and triangle points

A mixed law supplies a finite list of connected even walk tables.
Each table contains all unit edges.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V J : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : J → V → Bool} {M : J → I → Bool}

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- A law on one set of cities can supply a list of walks on a different set. -/
theorem Law.cover_walks {U : Type} [Fintype U] [DecidableEq U] (hw : Law v x a D M)
    (r : V) (y : U → U → ℝ) (W : J → Bool → U → U → ℕ)
    (hs : ∀ j z u w, W j z u w = W j z w u)
    (hd : ∀ j z u, W j z u u = 0)
    (he : ∀ j z u, Even (∑ w, W j z u w))
    (hc : ∀ j z f, PathSubtour.Nonconstant f → ∃ u w, 0 < W j z u w ∧ f u ≠ f w)
    (hb : ∀ u w, 3 * (((∑ z : J × Bool, W z.1 z.2 u w : ℕ) : ℝ)) ≤
      4 * Fintype.card (J × Bool) * y u w)
    (hu : ∀ j z u w, 1 ≤ y u w → 0 < W j z u w) : ChordLift.Covered y := by
  let k := 2 * ∑ j, bit (D j r)
  have hk : Fintype.card (J × Bool) = 3 * k := by
    rw [Fintype.card_prod,Fintype.card_bool,← hw.freq r]
    unfold k
    ring
  have hpos := Fintype.card_pos (α := J × Bool)
  let E := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨k,by omega,fun j => W (E j).1 (E j).2,fun j => hs _ _,?_,?_,
    fun j u w hh => hu _ _ u w hh.ge⟩
  · intro j f hf
    exact cut_count (W (E j).1 (E j).2) (hs _ _) (hd _ _) (he _ _) f (hc _ _ f hf)
  · intro u w
    rw [Equiv.sum_comp E (fun p => W p.1 p.2 u w)]
    have hbw := hb u w
    rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hbw
    linarith

/-- A connected mixed law gives a four-thirds walk budget. -/
theorem Law.mixed_cover (hw : Law v x a D M) (h : Mixed v t x)
    (hn : 3 ≤ Fintype.card V) (L : Selection v x a)
    (ht : ∀ i, L.r i = i → Tuned L D i)
    (hc : ∀ j z f, PathSubtour.Nonconstant f →
      ∃ u w, 0 < L.mixedWalk t (D j) (M j) z u w ∧ f u ≠ f w) :
    ChordLift.Covered x := by
  refine hw.cover_walks L.root x (fun j => L.mixedWalk t (D j) (M j))
    (fun j => L.mixedWalk_symm h (hw.valid j))
    (fun j => L.mixedWalk_zero h (D j) (M j))
    (fun j => L.mixed_degree_even h hn (hw.valid j)) hc (hw.mixed_edge_bound h L ht) ?_
  intro j z u w hu
  change 0 < L.mixedWalk t (D j) (M j) z u w
  rw [Selection.mixedWalk,L.walk_unit h.toFrame z (D j) (M j) u w hu]
  omega

#print axioms Law.cover_walks
#print axioms Law.mixed_cover

end
end SquareAxes
