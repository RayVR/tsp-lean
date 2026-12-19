import DegreeRatio

/-!
# Metric bound from quotient cuts

A tight quotient of a half-integral subtour point gives a block graph.
Each union of parts has the same cut size in the block graph and in two times the point.
A local rule for only these block graphs gives the metric tour bound for each finite order.
-/
namespace CutParityLaw

open Finset RailBridge FractionalCuts TSPRealTours

noncomputable section

section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each union of parts has the same cut size in the block graph and in two times `x`. -/
def QuotientCuts (x : V → V → ℝ) {T : Finset V} (P : Finpartition T)
    {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)) : Prop :=
  ∀ f : P.parts → Bool,
    ((outlet (lower e) (Prod.fst ∘ u) f : ℕ) : ℝ) =
      2 * FractionalCuts.cutWeight x ((selected P f).biUnion id)

/-- No obstruction occurs when the block cuts agree with `x`. -/
def QuotientRules (x : V → V → ℝ) : Prop :=
  ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P →
    ∀ {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
      (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)),
      QuotientCuts x P u e → ¬ Obstruction u e

/-- The block graph of a partition has the cut sizes of two times the graph point. -/
theorem quotient_cuts_of_part {E : Type} [Fintype E] (g : E → V × V)
    {T : Finset V} (P : Finpartition T)
    (r : Fin 4 ≃ ↥(rim g T)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)) :
    QuotientCuts (graphPoint 4 g) P (parentEnd r d) (partLink d) := by
  intro f
  have hcut : ((outlet (blockEdge g P) (cell P ∘ near g T ∘ r) f : ℕ) : ℝ) =
      ((rim g ((selected P f).biUnion id)).card : ℝ) := by
    exact_mod_cast part_cut_size r P f
  change ((outlet (blockEdge g P) (cell P ∘ near g T ∘ r) f : ℕ) : ℝ) = _
  rw [hcut, graphPoint_cut, ← rim_card]
  norm_num
  ring

/-- A shore without an order gives a tight quotient with an obstruction that obeys `QuotientCuts`. -/
theorem failed_root_quotient {E : Type} [Fintype E] {g : E → V × V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : SubtourFeasible (graphPoint 4 g))
    (o : V) (hn : ¬ OrderedShore g (univ.erase o)) :
    ∃ T : Finset V, o ∉ T ∧ ∃ P : Finpartition T, TightQuotient (graphPoint 4 g) P ∧
      ∃ (r : Fin 4 ≃ ↥(rim g T)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i)),
        (∀ i : P.parts, Shore (core g i) (near g i ∘ d i)) ∧
          QuotientCuts (graphPoint 4 g) P (parentEnd r d) (partLink d) ∧
          Obstruction (parentEnd r d) (partLink d) := by
  obtain ⟨T, ho, P, hP, r, d, hs, hf⟩ := failed_root hl hx o hn
  exact ⟨T, ho, P, hP, r, d, hs, quotient_cuts_of_part g P r d, hf⟩

/-- Local rules on quotient cuts give an ordered shore at each root. -/
theorem quotient_orders_at_all_roots (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (hr : QuotientRules x) :
    ∃ (D : Type) (_ : Fintype D) (d : D → V × V), x = graphPoint 4 d ∧
      (∀ e, (d e).1 ≠ (d e).2) ∧ ∀ o : V, OrderedShore d (univ.erase o) := by
  have hscale (i j) : ∃ m : ℕ, ((4 : ℕ) : ℝ) * x i j = 2 * (m : ℝ) := by
    obtain ⟨m, hm⟩ := hh i j
    exact ⟨m, by push_cast; linarith⟩
  obtain ⟨D, _, d, hl, _, _, rfl⟩ := graph_representation hx 4 (by decide) hscale
  refine ⟨D, _, d, rfl, hl, ?_⟩
  intro o
  by_contra hn
  obtain ⟨T, _, P, hP, r, q, _, hq, hf⟩ := failed_root_quotient hl hx o hn
  exact hr P hP _ _ hq hf

end

section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x : V → V → ℝ}

/-- Local rules on quotient cuts give the metric tour bound for each finite order. -/
theorem quotient_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (hr : QuotientRules x)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  obtain ⟨E, _, g, rfl, hl, ha⟩ := quotient_orders_at_all_roots hx hh hr
  obtain ⟨o, ho⟩ := exists_root_price g c hl hsym
  obtain ⟨l, htour, hm⟩ := (ha o).rooted_four_thirds g hl o r c hsym hz ht
  refine ⟨l, htour, hm.trans ?_⟩
  calc
    _ ≤ (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * (4 * objective c (graphPoint 4 g) / Fintype.card V) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ho (by norm_num)) _
    _ = _ := by ring

/-- A metric gap gives a tight quotient with an obstruction that obeys `QuotientCuts`. -/
theorem quotient_obstruction_of_gap (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ l, IsTour r l →
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x < pathCost c r l r) :
    ∃ (T : Finset V) (P : Finpartition T), TightQuotient x P ∧
      ∃ (B : Type) (_ : Fintype B) (u : Fin 4 → P.parts × Fin 4)
        (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)),
        QuotientCuts x P u e ∧ Obstruction u e := by
  by_contra hn
  have hr : QuotientRules x := fun {T} P hp {B} inst u e hq h =>
    hn ⟨T, P, hp, B, inst, u, e, hq, h⟩
  obtain ⟨l, hl, hc⟩ := quotient_ratio hx hh hr r c hsym hz ht
  exact (not_le_of_gt (hgap l hl)) hc

end

#print axioms quotient_cuts_of_part
#print axioms failed_root_quotient
#print axioms quotient_orders_at_all_roots
#print axioms quotient_ratio
#print axioms quotient_obstruction_of_gap

end
end CutParityLaw
