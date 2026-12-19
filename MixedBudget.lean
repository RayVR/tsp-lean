import MixedCounts

/-!
# Walk budgets for mixed square and triangle points

A mixed law supplies a finite list of connected even walk tables.
-/

namespace SquareAxes

open Finset FractionalCuts
open RailBridge.Subdivision

noncomputable section

variable {I T V J : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : J → V → Bool} {M : J → I → Bool}

/-- A connected mixed law gives a four-thirds walk budget. -/
theorem Law.mixed_budget (hw : Law v x a D M) (h : Mixed v t x)
    (hn : 3 ≤ Fintype.card V) (L : Selection v x a)
    (ht : ∀ i, L.r i = i → Tuned L D i)
    (hc : ∀ j z f, PathSubtour.Nonconstant f →
      ∃ u w, 0 < L.mixedWalk t (D j) (M j) z u w ∧ f u ≠ f w) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  let k := 2 * ∑ j, bit (D j L.root)
  have hk : Fintype.card (J × Bool) = 3 * k := by
    rw [Fintype.card_prod,Fintype.card_bool,← hw.freq L.root]
    unfold k
    ring
  have hpos := Fintype.card_pos (α := J × Bool)
  let E := (Fintype.equivFinOfCardEq hk).symm
  let W := fun p : J × Bool => L.mixedWalk t (D p.1) (M p.1) p.2
  refine ⟨k,by omega,fun j => W (E j),?_,?_,?_⟩
  · intro j u w
    exact L.mixedWalk_symm h (hw.valid _) (E j).2 u w
  · intro j f hf
    let p := E j
    have st := hw.valid p.1
    exact cut_count (W p) (L.mixedWalk_symm h st p.2)
      (L.mixedWalk_zero h (D p.1) (M p.1) p.2)
      (L.mixed_degree_even h hn st p.2) f (hc p.1 p.2 f hf)
  intro u w
  rw [Equiv.sum_comp E (fun p => W p u w)]
  have hb := hw.mixed_edge_bound h L ht u w
  rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hb
  change 3 * ((∑ p, W p u w : ℕ) : ℝ) ≤ _ at hb
  linarith

#print axioms Law.mixed_budget

end
end SquareAxes
