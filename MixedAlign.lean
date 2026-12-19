import MixedSeries
import MixedBitLaw
import SquareTuning

/-!
# Alignment across a cut with one unit edge

A permutation that preserves the status of the square also preserves the bit of the unit edge.
It aligns the two row positions and keeps all other gap counts.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

variable {J : Type} [Fintype J] {D : J → V → Bool} {M : J → I → Bool}
    {a : I → Bool}

/-- Permute one shore to align the two rows. The unit edge keeps its multiplicity. -/
theorem Law.align_terminal (hw : Law v x a D M) (h : Mixed v t x)
    {i : I} {g : V → Bool} (ha : Along (view v g i) (a i))
    (hc : ∀ k, k ≠ i → ∀ p q, view v g k p = view v g k q)
    (ht : ∀ k p q, g (t (k,p)) = g (t (k,q)))
    {u w : V} (hu : 1 ≤ x u w)
    (he : ∀ l r, 1 ≤ x l r → g l ≠ g r → (l = u ∧ r = w) ∨ (l = w ∧ r = u))
    (hs : ∀ j, M j i = D j u) :
    ∃ D' : J → V → Bool, ∃ M', Law v x a D' M' ∧ gapTotal v a D' i = 0 ∧
      ∀ k, k ≠ i → gapTotal v a D' k = gapTotal v a D k := by
  have hg : Rows v (fun _ _ => 0) a g := by
    constructor
    · simp [Link]
    intro k p q hpq
    by_cases hk : k = i
    · subst k
      exact ha.same _ _ hpq
    exact hc k hk p q
  have hi (k) (hk : Crosses v g k) : k = i := by
    by_contra hki
    exact hk (hc k hki _ _)
  obtain ⟨s,h1,h0⟩ := hg.inside (i := i) ha.different
  obtain ⟨σ,hσ⟩ := align (hw.match_freq i) (hw.freq (tip v a i s false))
    (hw.freq (tip v a i (!s) false)) (fun j hj => (hw.valid j).off hj _ _)
    (fun j hj => (hw.valid j).off hj _ _)
  have hm (j k) (hk : Crosses v g k) : M (σ j) k = M j k := by
    rw [hi k hk]
    exact (hσ j).1
  have hf (j l r) (hl : 1 ≤ x l r) (hgr : g l ≠ g r) : D (σ j) l = D j l := by
    have hkeep : D (σ j) u = D j u := by rw [←hs,←hs,(hσ j).1]
    rcases he l r hl hgr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hkeep
    rw [← (hw.valid (σ j)).unit _ _ hu,← (hw.valid j).unit _ _ hu,hkeep]
  have htri (l r) (hl : l ∉ Set.range v) (hlr : x l r = 1/2) : g l = g r := by
    obtain ⟨k,p,q,_,rfl,rfl⟩ := h.link hl hlr
    exact ht k p q
  refine ⟨_,_,hw.splice_cross hg σ hm hf htri,?_,?_⟩
  · refine sum_eq_zero fun j _ => ?_
    rw [gap_side _ _ _ i s]
    simp only [changeRows,h1,h0,↓reduceIte,Bool.false_eq_true,(hσ j).2,Bool.xor_self]
    rfl
  intro k hk
  exact hg.gap_sum σ D (fun hcross => hk (hi k hcross))

#print axioms Law.align_terminal

end
end SquareAxes
