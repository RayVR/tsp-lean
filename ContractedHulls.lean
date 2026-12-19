import HullShore
import ShoreGluing
import RelabelPoint

/-!
# Four-thirds limit from two contracted tour hulls

Contract each shore of a symmetric nonnegative table `x` on `U ⊕ V` to `none`.
If the two contracted points are in the convex hull of `TourHull.points`,
`tour_hull_shore_law` gives a connected parity law on each shore.
Then `path_law_glue_four_thirds` gives a metric tour at each root `r`.
Its cost is not more than `4 / 3` of the objective minus `1 / 3` of the cross sum.
This gives a necessary condition for a strict counterexample at each cut.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

/-- Contract the right shore `V` of `x` to `none : Option U`.
The incident weights at `none` are the row sums of `x` across the cut. -/
def contractRight {U V : Type} [Fintype V]
    (x : (U ⊕ V) → (U ⊕ V) → ℝ) : Option U → Option U → ℝ
  | none, none => 0
  | none, some u => ∑ v : V, x (Sum.inl u) (Sum.inr v)
  | some u, none => ∑ v : V, x (Sum.inl u) (Sum.inr v)
  | some u₁, some u₂ => x (Sum.inl u₁) (Sum.inl u₂)

/-- Contract the left shore `U` of `x` to `none : Option V` with `Sum.swap`.
For a symmetric table `x`, the incident weights at `none` are the column sums across the cut. -/
def contractLeft {U V : Type} [Fintype U]
    (x : (U ⊕ V) → (U ⊕ V) → ℝ) : Option V → Option V → ℝ :=
  contractRight (fun a b => x a.swap b.swap)

/-- Connect two contracted points in the tour hull on `U ⊕ V` for the `4 / 3` tour limit.
The tour bound subtracts one third of the cross cost from four thirds of the objective. -/
theorem contracted_hulls_four_thirds {U V : Type}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (r : U ⊕ V) {x : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hx_sym : ∀ a b, x a b = x b a) (hxn : ∀ a b, 0 ≤ x a b)
    (hU : contractRight x ∈ convexHull ℝ (TourHull.points (none : Option U)))
    (hV : contractLeft x ∈ convexHull ℝ (TourHull.points (none : Option V)))
    {c : (U ⊕ V) → (U ⊕ V) → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u : U, ∑ v : V, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := by
  obtain ⟨I, instI, EU, instEU, p, gU, aU, bU, hp0, hp1, heU, hcU, hendU, hcostU⟩ :=
    tour_hull_shore_law hU
  letI : Fintype I := instI
  letI : ∀ i, Fintype (EU i) := instEU
  obtain ⟨J, instJ, EV, instEV, q, gV, aV, bV, hq0, hq1, heV, hcV, hendV, hcostV⟩ :=
    tour_hull_shore_law hV
  letI : Fintype J := instJ
  letI : ∀ j, Fintype (EV j) := instEV
  have hrows : ∀ u : U, (∑ v : V, x (Sum.inl u) (Sum.inr v)) = expectedEndpoint p aU bU u := by
    intro u
    exact (hendU u).symm
  have hcols : ∀ v : V, (∑ u : U, x (Sum.inl u) (Sum.inr v)) = expectedEndpoint q aV bV v := by
    intro v
    calc
      (∑ u : U, x (Sum.inl u) (Sum.inr v))
          = ∑ u : U, x (Sum.inr v) (Sum.inl u) :=
            sum_congr rfl fun u _ => hx_sym (Sum.inl u) (Sum.inr v)
      _ = contractLeft x none (some v) := rfl
      _ = expectedEndpoint q aV bV v := (hendV v).symm
  have hcostU' :
      (∑ i, p i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
        FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
          (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)) :=
    le_of_eq (hcostU (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂)) fun u₁ u₂ => hsym _ _)
  have hcostV' :
      (∑ j, q j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
        FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
          (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂)) :=
    le_of_eq (hcostV (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂)) fun v₁ v₂ => hsym _ _)
  exact path_law_glue_four_thirds r hx_sym p gU aU bU q gV aV bV
    hp0 hp1 hq0 hq1 heU hcU heV hcV hxn hrows hcols hsym h0 htri hcostU' hcostV'

/-- Divide `W` into a cut `S` and its complement `Sᶜ`. -/
def cutEquiv {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) :
    {w // w ∈ S} ⊕ {w // w ∈ Sᶜ} ≃ W :=
  (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun _ => mem_compl)).trans (Equiv.sumCompl (· ∈ S))

/-- Contract the complement of `S` to `none : Option {w // w ∈ S}`.
The incident weights at `none` are the sums of `x` from each vertex of `S` to `Sᶜ`. -/
def contractOutside {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) (x : W → W → ℝ) :
    Option {w // w ∈ S} → Option {w // w ∈ S} → ℝ
  | none, none => 0
  | none, some u => ∑ v ∈ Sᶜ, x u.1 v
  | some u, none => ∑ v ∈ Sᶜ, x u.1 v
  | some u₁, some u₂ => x u₁.1 u₂.1

private theorem contractRight_cutEquiv {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) (x : W → W → ℝ) :
    contractRight (fun a b => x (cutEquiv S a) (cutEquiv S b)) = contractOutside S x := by
  funext a b
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some u =>
      change (∑ v : {w // w ∈ Sᶜ}, x u.1 v.1) = ∑ v ∈ Sᶜ, x u.1 v
      exact Finset.sum_coe_sort Sᶜ (fun v => x u.1 v)
  | some u =>
    cases b with
    | none =>
      change (∑ v : {w // w ∈ Sᶜ}, x u.1 v.1) = ∑ v ∈ Sᶜ, x u.1 v
      exact Finset.sum_coe_sort Sᶜ (fun v => x u.1 v)
    | some u₂ => rfl

private theorem contractLeft_cutEquiv {W : Type} [Fintype W] [DecidableEq W]
    (S : Finset W) (x : W → W → ℝ) :
    contractLeft (fun a b => x (cutEquiv S a) (cutEquiv S b)) = contractOutside Sᶜ x := by
  funext a b
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some v =>
      change (∑ u : {w // w ∈ S}, x v.1 u.1) = ∑ u ∈ Sᶜᶜ, x v.1 u
      rw [compl_compl]
      exact Finset.sum_coe_sort S (fun u => x v.1 u)
  | some v =>
    cases b with
    | none =>
      change (∑ u : {w // w ∈ S}, x v.1 u.1) = ∑ u ∈ Sᶜᶜ, x v.1 u
      rw [compl_compl]
      exact Finset.sum_coe_sort S (fun u => x v.1 u)
    | some v₂ => rfl

/-- Apply `contracted_hulls_four_thirds` to a cut `S` on a finite vertex set `W`. -/
theorem contracted_cut_hulls_four_thirds {W : Type} [Fintype W] [DecidableEq W]
    (r : W) (S : Finset W) {x : W → W → ℝ}
    (hx_sym : ∀ a b, x a b = x b a) (hxn : ∀ a b, 0 ≤ x a b)
    (hS : contractOutside S x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ S})))
    (hSc : contractOutside Sᶜ x ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ Sᶜ})))
    {c : W → W → ℝ}
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v := by
  let e := cutEquiv S
  let x' : ({w // w ∈ S} ⊕ {w // w ∈ Sᶜ}) → ({w // w ∈ S} ⊕ {w // w ∈ Sᶜ}) → ℝ :=
    fun a b => x (e a) (e b)
  let c' : ({w // w ∈ S} ⊕ {w // w ∈ Sᶜ}) → ({w // w ∈ S} ⊕ {w // w ∈ Sᶜ}) → ℝ :=
    fun a b => c (e a) (e b)
  have hS' : contractRight x' ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ S})) := by
    rw [show contractRight x' = contractOutside S x from contractRight_cutEquiv S x]
    exact hS
  have hSc' : contractLeft x' ∈
      convexHull ℝ (TourHull.points (none : Option {w // w ∈ Sᶜ})) := by
    rw [show contractLeft x' = contractOutside Sᶜ x from contractLeft_cutEquiv S x]
    exact hSc
  obtain ⟨l', hl', hcost'⟩ := contracted_hulls_four_thirds (e.symm r)
    (fun a b => hx_sym (e a) (e b)) (fun a b => hxn (e a) (e b))
    hS' hSc' (fun a b => hsym (e a) (e b)) (fun a => h0 (e a))
    (fun a b d => htri (e a) (e b) (e d))
  have hl : TSPRealTours.IsTour r (l'.map e) := by
    simpa using SelectedCutTours.isTour_map_equiv e.symm hl'
  have hpath : TSPRealTours.pathCost c' (e.symm r) l' (e.symm r) =
      TSPRealTours.pathCost c r (l'.map e) r := by
    simpa [c'] using (DirectedProjection.pathCost_map e c (e.symm r) l' (e.symm r)).symm
  have hobj : FractionalCuts.objective c' x' = FractionalCuts.objective c x :=
    HalfCuts.objective_relabel e c x
  have hcross :
      (∑ u : {w // w ∈ S}, ∑ v : {w // w ∈ Sᶜ},
          x' (Sum.inl u) (Sum.inr v) * c' (Sum.inl u) (Sum.inr v)) =
        ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v := by
    calc
      (∑ u : {w // w ∈ S}, ∑ v : {w // w ∈ Sᶜ}, x u.1 v.1 * c u.1 v.1)
          = ∑ u : {w // w ∈ S}, ∑ v ∈ Sᶜ, x u.1 v * c u.1 v :=
            sum_congr rfl fun u _ => Finset.sum_coe_sort Sᶜ (fun v => x u.1 v * c u.1 v)
      _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v :=
            Finset.sum_coe_sort S (fun u => ∑ v ∈ Sᶜ, x u v * c u v)
  refine ⟨l'.map e, hl, ?_⟩
  rw [← hpath, ← hobj, ← hcross]
  exact hcost'

/-- In a strict counterexample, the two contractions cannot each belong to the tour hull. -/
theorem strict_counterexample_outside_contracted_hull
    {W : Type} [Fintype W] [DecidableEq W]
    (r : W) {x c : W → W → ℝ}
    (hx_sym : ∀ a b, x a b = x b a) (hxn : ∀ a b, 0 ≤ x a b)
    (hsym : ∀ a b, c a b = c b a) (h0 : ∀ a, c a a = 0)
    (htri : ∀ a b d, c a d ≤ c a b + c b d)
    (hcounter : ∀ l, TSPRealTours.IsTour r l →
      (4 / 3 : ℝ) * FractionalCuts.objective c x < TSPRealTours.pathCost c r l r) :
    ∀ S : Finset W,
      contractOutside S x ∉
        convexHull ℝ (TourHull.points (none : Option {w // w ∈ S})) ∨
      contractOutside Sᶜ x ∉
        convexHull ℝ (TourHull.points (none : Option {w // w ∈ Sᶜ})) := by
  intro S
  by_contra hboth
  push_neg at hboth
  obtain ⟨l, hl, hcost⟩ :=
    contracted_cut_hulls_four_thirds r S hx_sym hxn hboth.1 hboth.2 hsym h0 htri
  have hcross_nonneg : 0 ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v * c u v := by
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hxn u v) ?_
    have h := htri u v u
    rw [h0, hsym v u] at h
    linarith
  linarith [hcounter l hl]

#print axioms contracted_hulls_four_thirds
#print axioms contracted_cut_hulls_four_thirds
#print axioms strict_counterexample_outside_contracted_hull

end
end RailBridge
