import CubicCutCount
import LineBlockRatio
import ChosenQuotient

/-!
# Metric bound from simple cubic blocks

A tight quotient with the cut counts of a simple cubic graph gives a line-graph block.
Each half-integral subtour point with only small blocks and cubic blocks obeys the metric tour bound.
Each split with a maximum of four children or a cubic block gives a `Chosen` set.
-/

namespace CutParityLaw

open Finset RailBridge RailBridge.Subdivision FractionalCuts TSPRealTours
  CutParityLaw.Triangles

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- The quotient cuts of `x` on `P` are equal to the mixed-vertex counts of a simple cubic graph. -/
def IsCubicBlock (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (G : SimpleGraph W) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 3 ∧
    (∀ z : W → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card) ∧
    (∀ z : W → Bool,
      (∃ u v : W, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : W, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card) ∧
    (∀ a b c : W, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
    (∀ a b c d : W, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False) ∧
    3 < Fintype.card ↥G.edgeSet ∧
    ∃ (r : ↥G.edgeSet) (η : Child r ≃ P.parts),
      ∀ f : P.parts → Bool,
        FractionalCuts.cutWeight x ((selected P f).biUnion id) =
          ((univ.filter fun v : W =>
            (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ edgeColor r (f ∘ η) e = false) ∧
            (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ edgeColor r (f ∘ η) e = true)).card : ℝ)

private theorem dart_cross_card {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (z : W → Bool) :
    (univ.filter fun i : ↥G.edgeSet => z (d (i, false)).fst ≠ z (d (i, true)).fst).card =
      (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card := by
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  have hsym : d (e, true) = (d (e, false)).symm := by
    simpa using ht (e, false)
  have hfst : (d (e, true)).fst = (d (e, false)).snd := by
    rw [hsym]
    rfl
  rw [hfst]
  constructor
  · intro hne
    exact ⟨(d (e, false)).fst, (d (e, false)).snd, (he (e, false)).symm, hne⟩
  · rintro ⟨u, v, huv, hne⟩
    have hedge : s((d (e, false)).fst, (d (e, false)).snd) = s(u, v) := by
      simpa [SimpleGraph.Dart.edge] using (he (e, false)).trans huv
    rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hne
    · rw [h1, h2]
      exact hne.symm

/-- A cubic block gives a line-graph block. -/
theorem IsCubicBlock.isLineBlock {T : Finset V} {P : Finpartition T}
    (h : IsCubicBlock x P) : IsLineBlock x P := by
  obtain ⟨W, _, _, G, _, hg, h3g, h4g, htri, hfour, hsize, r, η, hcut⟩ := h
  obtain ⟨d, R, he, ht, hR, hR3, _, hsame⟩ := exists_cubic_darts hg
  have h3d : ∀ z : W → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun i : ↥G.edgeSet => z (d (i, false)).fst ≠ z (d (i, true)).fst).card := by
    intro z hz
    rw [dart_cross_card d he ht z]
    exact h3g z hz
  have h4d : ∀ z : W → Bool,
      (∃ u v : W, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : W, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun i : ↥G.edgeSet => z (d (i, false)).fst ≠ z (d (i, true)).fst).card := by
    intro z ht2 hf2
    rw [dart_cross_card d he ht z]
    exact h4g z ht2 hf2
  obtain ⟨h3, hstrict⟩ := cubic_block_cuts d R ht hsame r h3d h4d
  have hspace : Spaced R r :=
    spaced_of_root_short_free d R he hsame r (root_short_free d he ht htri hfour r)
  refine ⟨↥G.edgeSet, inferInstance, inferInstance, R, r, hR, hR3,
    h3, hsize, hspace, hstrict, η, ?_⟩
  intro f
  rw [hcut f, cubic_outlet_eq d R he ht hR hR3 hsame r (f ∘ η)]
  push_cast
  rfl

/-- A tight quotient with a maximum of four children or a cubic block gives `Chosen`. -/
theorem Chosen.split_of_cubic {T : Finset V} (P : Finpartition T)
    (hP : TightQuotient x P)
    (hchild : ∀ A ∈ P.parts, Chosen x A)
    (hb : P.parts.card ≤ 4 ∨ IsCubicBlock x P) :
    Chosen x T :=
  Chosen.split P hP hchild fun u e hq =>
    line_block_rule P (hb.imp_right IsCubicBlock.isLineBlock) u e hq

/-- Small blocks and cubic blocks give the metric tour bound for each finite order. -/
theorem cubic_block_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hb : ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P →
      P.parts.card ≤ 4 ∨ IsCubicBlock x P)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  haveI : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hcompl : ({r} : Finset V)ᶜ = ∅ := by
      ext w
      simp [Subsingleton.elim w r]
    have hd := hx.degree_two r
    simp [degree, cutWeight, crossWeight, hcompl] at hd
  exact line_block_ratio hx hh
    (fun P hP => (hb P hP).imp_right IsCubicBlock.isLineBlock)
    r c hsym hz ht

#print axioms IsCubicBlock.isLineBlock
#print axioms Chosen.split_of_cubic
#print axioms cubic_block_ratio

end
end CutParityLaw
