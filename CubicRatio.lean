import CubicCutCount
import LineBlockRatio
import ChosenQuotient

/-!
# Metric bound from simple cubic blocks

A cubic quotient gives a dart rotation with the dart cut limit and equal open shore cuts.
A cubic quotient with a clear root edge gives a line-graph block.
Each split with a maximum of four children or a cubic block gives a `Chosen` set.
Each half-integral subtour point with only small blocks and cubic blocks obeys the metric tour bound.
-/

namespace CutParityLaw

open Finset RailBridge RailBridge.Subdivision FractionalCuts TSPRealTours
  CutParityLaw.Triangles

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each quotient cut equals the number of vertices incident to edges of the two colors. -/
def CubicQuotient (x : V → V → ℝ) {T : Finset V} (P : Finpartition T)
    {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (r : ↥G.edgeSet) : Prop :=
  G.IsRegularOfDegree 3 ∧
  (∀ z : W → Bool, PathSubtour.Nonconstant z →
    3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card) ∧
  ∃ η : Child r ≃ P.parts,
    ∀ f : P.parts → Bool,
      FractionalCuts.cutWeight x ((selected P f).biUnion id) =
        ((univ.filter fun v : W =>
          (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ edgeColor r (f ∘ η) e = false) ∧
          (∃ e : ↥G.edgeSet, v ∈ e.1 ∧ edgeColor r (f ∘ η) e = true)).card : ℝ)

/-- A cubic block is a cubic quotient with a clear root edge. -/
def IsCubicBlock (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (G : SimpleGraph W) (_ : DecidableRel G.Adj) (r : ↥G.edgeSet),
    CubicQuotient x P G r ∧ ClearRoot G r

/-- A cubic quotient gives a dart rotation with the dart cut limit and equal open shore cuts. -/
theorem CubicQuotient.rotation {T : Finset V} {P : Finpartition T}
    {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {r : ↥G.edgeSet}
    (h : CubicQuotient x P G r) :
    ∃ (d : (↥G.edgeSet × Bool) ≃ G.Dart)
      (R : Equiv.Perm (↥G.edgeSet × Bool))
      (hR : ∀ p, p.1 ≠ (R p).1)
      (hR3 : ∀ p, R (R (R p)) = p),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      (∀ f : ↥G.edgeSet × Bool → Bool, (∀ p, f (R p) = f p) →
        PathSubtour.Nonconstant f →
        3 ≤ (univ.filter fun i : ↥G.edgeSet => f (i, false) ≠ f (i, true)).card) ∧
      3 < Fintype.card ↥G.edgeSet ∧
      ∃ η : Child r ≃ P.parts,
        ∀ f : P.parts → Bool,
          2 * FractionalCuts.cutWeight x ((selected P f).biUnion id) =
            ((outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
              (Prod.fst ∘ openPorts R r hR hR3 (fun _ => Equiv.refl (Fin 4)))
              (f ∘ η) : ℕ) : ℝ) := by
  obtain ⟨hg, h3g, η, hcut⟩ := h
  have hsize : 3 < Fintype.card ↥G.edgeSet := by
    have := five_le_edge_card_of_cut h3g r
    omega
  obtain ⟨d, R, he, ht, hR, hR3, _, hsame⟩ := exists_cubic_darts hg
  refine ⟨d, R, hR, hR3, he, ht, hsame, cubic_block_cuts d R he ht hsame h3g, hsize, η, ?_⟩
  intro f
  rw [hcut f, cubic_outlet_eq d R he ht hR hR3 hsame r (f ∘ η)]
  push_cast
  rfl

/-- A cubic block gives a line-graph block. -/
theorem IsCubicBlock.isLineBlock {T : Finset V} {P : Finpartition T}
    (h : IsCubicBlock x P) : IsLineBlock x P := by
  obtain ⟨W, _, _, G, _, r, hq, hclear⟩ := h
  obtain ⟨d, R, hR, hR3, he, ht, hsame, h3, hsize, η, hcut⟩ := hq.rotation
  exact ⟨↥G.edgeSet, inferInstance, inferInstance, R, r, hR, hR3, h3, hsize,
    clear_root_cover d R he ht hR hR3 hsame hq.2.1 r hclear, η, hcut⟩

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

#print axioms CubicQuotient.rotation
#print axioms IsCubicBlock.isLineBlock
#print axioms Chosen.split_of_cubic
#print axioms cubic_block_ratio

end
end CutParityLaw
