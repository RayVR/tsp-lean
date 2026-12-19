import PairTransportBound

/-!
# General pair contraction step

This file gives the contraction reduction on `V × Bool` without a global quotient assumption.
For each subtour-feasible table `x` on `V × Bool`, the proof gives one subtour-feasible table `z`
on `V` for all metrics `c`.
Each four-thirds quotient tour for `meanDist c` and `z` rotates to a minimum-cost rung.
It then gives a tour at each root of `V × Bool` with an explicit cost bound.

With a bound on each rung, the credit covers the minimum-rung term.
With the smaller-case hypothesis, each counterexample breaks the bound on the rung for each matching.
A balanced unit-pair lift of a given table `z` keeps the four-thirds bound.
-/

namespace PairMeanCost

open Finset FractionalCuts TSPRealTours

section ContractionStep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A quotient tour for `meanDist c` and `z` gives a tour at each root of `V × Bool`
with the minimum-rung credit term. -/
theorem exists_tour_credit_of_quotient_tour [Nonempty V]
    {c x : V × Bool → V × Bool → ℝ} {z : V → V → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hxsym : ∀ u v, x u v = x v u)
    (hxdiag : ∀ u, x u u = 0)
    (hxnonneg : ∀ u v, 0 ≤ x u v)
    (hzobj : objective (meanDist c) z ≤ objective (meanDist c) (collapsed x))
    (r₀ : V) (l₀ : List V) (ht₀ : IsTour r₀ l₀)
    (hql : pathCost (meanDist c) r₀ l₀ r₀ ≤ (4 / 3 : ℝ) * objective (meanDist c) z)
    (root : V × Bool) :
    ∃ t : List (V × Bool), IsTour root t ∧
      pathCost c root t root ≤
        (4 / 3 : ℝ) * objective c x -
          (1 / 3 : ℝ) *
            ((∑ i : V,
                (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) *
                  c (i, false) (i, true)) -
              3 * (univ.inf' univ_nonempty fun i : V => c (i, false) (i, true))) := by
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_mem_eq_inf' (s := (univ : Finset V)) univ_nonempty
      (fun i : V => c (i, false) (i, true))
  obtain ⟨l, ht, hrot⟩ := SelectedCutTours.reanchor r r₀ ht₀
  obtain ⟨t, ht_root, hsurplus⟩ := exists_tour_surplus_of_contracted
    hcsym hzero hctri hxsym hxdiag hxnonneg hzobj r l ht root
  have hcost_r : pathCost (meanDist c) r l r = pathCost (meanDist c) r₀ l₀ r₀ :=
    hrot (meanDist c)
  exact ⟨t, ht_root, by linarith⟩

/-- Each subtour-feasible table `x` on `V × Bool` gives one subtour-feasible table `z`
on `V` for all metrics `c`.
Each four-thirds quotient tour for `meanDist c` and `z` gives a tour at each root
of `V × Bool` with the minimum-rung credit term. -/
theorem exists_contracted_tour_credit [Nontrivial V]
    {x : V × Bool → V × Bool → ℝ} (hx : SubtourFeasible x) :
    ∃ z : V → V → ℝ, SubtourFeasible z ∧
      ∀ (c : V × Bool → V × Bool → ℝ),
        (∀ u v, c u v = c v u) →
        (∀ u, c u u = 0) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        ∀ (r₀ : V) (l₀ : List V),
          IsTour r₀ l₀ →
          pathCost (meanDist c) r₀ l₀ r₀ ≤ (4 / 3 : ℝ) * objective (meanDist c) z →
          ∀ root : V × Bool,
            ∃ t : List (V × Bool), IsTour root t ∧
              pathCost c root t root ≤
                (4 / 3 : ℝ) * objective c x -
                  (1 / 3 : ℝ) *
                    ((∑ i : V,
                        (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) *
                          c (i, false) (i, true)) -
                      3 * (univ.inf' univ_nonempty fun i : V => c (i, false) (i, true))) := by
  obtain ⟨z, hz, hzcost⟩ := exists_contracted hx
  refine ⟨z, hz, fun c hcsym hzero hctri r₀ l₀ ht₀ hql root => ?_⟩
  have hzobj := hzcost (meanDist c) (meanDist_symm hcsym) (meanDist_triangle hctri)
  exact exists_tour_credit_of_quotient_tour
    hcsym hzero hctri hx.symm hx.diag_zero hx.nonneg hzobj r₀ l₀ ht₀ hql root

/-- The bound on each rung gives the minimum-rung credit inequality. -/
theorem min_rung_credit_of_pointwise [Nonempty V]
    {c x : V × Bool → V × Bool → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hpt : ∀ i : V,
      3 + 4 * imbalance x i + 3 / (Fintype.card V : ℝ) ≤ 4 * x (i, false) (i, true)) :
    3 * (univ.inf' univ_nonempty fun i : V => c (i, false) (i, true)) ≤
      ∑ i : V,
        (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) *
          c (i, false) (i, true) := by
  let rmin : ℝ := univ.inf' univ_nonempty fun i : V => c (i, false) (i, true)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : V,
      (3 / (Fintype.card V : ℝ)) * rmin ≤
        (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) * c (i, false) (i, true) := by
    intro i
    have hci : 0 ≤ c (i, false) (i, true) := by
      linarith [hctri (i, false) (i, true) (i, false), hzero (i, false), hcsym (i, true) (i, false)]
    have hrle : rmin ≤ c (i, false) (i, true) :=
      Finset.inf'_le (fun j : V => c (j, false) (j, true)) (mem_univ i)
    have h1 : (3 / (Fintype.card V : ℝ)) * rmin ≤
        (3 / (Fintype.card V : ℝ)) * c (i, false) (i, true) :=
      mul_le_mul_of_nonneg_left hrle (by positivity)
    have h2 : (3 / (Fintype.card V : ℝ)) * c (i, false) (i, true) ≤
        (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) * c (i, false) (i, true) :=
      mul_le_mul_of_nonneg_right (by linarith [hpt i]) hci
    exact le_trans h1 h2
  calc
    3 * rmin = ∑ _i : V, (3 / (Fintype.card V : ℝ)) * rmin := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    _ ≤ ∑ i : V,
        (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) * c (i, false) (i, true) :=
      Finset.sum_le_sum fun i _ => hterm i

/-- With the bound on each rung, a four-thirds quotient tour for `z`
gives a four-thirds tour at each root of `V × Bool`. -/
theorem exists_tour_four_thirds_of_pointwise [Nonempty V]
    {c x : V × Bool → V × Bool → ℝ} {z : V → V → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hxsym : ∀ u v, x u v = x v u)
    (hxdiag : ∀ u, x u u = 0)
    (hxnonneg : ∀ u v, 0 ≤ x u v)
    (hzobj : objective (meanDist c) z ≤ objective (meanDist c) (collapsed x))
    (hpt : ∀ i : V,
      3 + 4 * imbalance x i + 3 / (Fintype.card V : ℝ) ≤ 4 * x (i, false) (i, true))
    (r₀ : V) (l₀ : List V) (ht₀ : IsTour r₀ l₀)
    (hql : pathCost (meanDist c) r₀ l₀ r₀ ≤ (4 / 3 : ℝ) * objective (meanDist c) z)
    (root : V × Bool) :
    ∃ t : List (V × Bool), IsTour root t ∧
      pathCost c root t root ≤ (4 / 3 : ℝ) * objective c x := by
  obtain ⟨t, ht, hcost⟩ := exists_tour_credit_of_quotient_tour
    hcsym hzero hctri hxsym hxdiag hxnonneg hzobj r₀ l₀ ht₀ hql root
  have hcred := min_rung_credit_of_pointwise hcsym hzero hctri hpt
  exact ⟨t, ht, by linarith⟩

/-- With the bound on each rung, one subtour-feasible table `z` on `V`
gives a four-thirds tour on `V × Bool` from each four-thirds quotient tour. -/
theorem exists_contracted_four_thirds_of_pointwise [Nontrivial V]
    {x : V × Bool → V × Bool → ℝ} (hx : SubtourFeasible x)
    (hpt : ∀ i : V,
      3 + 4 * imbalance x i + 3 / (Fintype.card V : ℝ) ≤ 4 * x (i, false) (i, true)) :
    ∃ z : V → V → ℝ, SubtourFeasible z ∧
      ∀ (c : V × Bool → V × Bool → ℝ),
        (∀ u v, c u v = c v u) →
        (∀ u, c u u = 0) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        ∀ (r₀ : V) (l₀ : List V),
          IsTour r₀ l₀ →
          pathCost (meanDist c) r₀ l₀ r₀ ≤ (4 / 3 : ℝ) * objective (meanDist c) z →
          ∀ root : V × Bool,
            ∃ t : List (V × Bool), IsTour root t ∧
              pathCost c root t root ≤ (4 / 3 : ℝ) * objective c x := by
  obtain ⟨z, hz, hstep⟩ := exists_contracted_tour_credit hx
  refine ⟨z, hz, fun c hcsym hzero hctri r₀ l₀ ht₀ hql root => ?_⟩
  obtain ⟨t, ht, hcost⟩ := hstep c hcsym hzero hctri r₀ l₀ ht₀ hql root
  have hcred := min_rung_credit_of_pointwise hcsym hzero hctri hpt
  exact ⟨t, ht, by linarith⟩

/-- With the smaller-case hypothesis on `V`, each counterexample on `V × Bool`
has a pair that breaks the bound on the rung. -/
theorem exists_violating_pair_of_counterexample [Nontrivial V]
    (hsmall : ∀ (z : V → V → ℝ), SubtourFeasible z →
      ∀ (d : V → V → ℝ),
        (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
        ∃ r : V, ∃ l : List V, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : V × Bool → V × Bool → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (root : V × Bool)
    (hce : ∀ t : List (V × Bool), IsTour root t →
      (4 / 3 : ℝ) * objective c x < pathCost c root t root) :
    ∃ i : V,
      4 * x (i, false) (i, true) <
        3 + 4 * imbalance x i + 3 / (Fintype.card V : ℝ) := by
  by_contra hle
  push_neg at hle
  obtain ⟨z, hz, hstep⟩ := exists_contracted_four_thirds_of_pointwise hx hle
  obtain ⟨r₀, l₀, ht₀, hql⟩ := hsmall z hz (meanDist c)
    (meanDist_symm hcsym) (meanDist_diag hcsym hzero hctri) (meanDist_triangle hctri)
  obtain ⟨t, ht, hcost⟩ := hstep c hcsym hzero hctri r₀ l₀ ht₀ hql root
  linarith [hce t ht]

private lemma cutWeight_comp_equiv {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (x : W → W → ℝ) (e : U ≃ W) (S : Finset U) :
    cutWeight (fun u v => x (e u) (e v)) S = cutWeight x (S.map e.toEmbedding) := by
  have hcompl : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨e.symm w, fun hmem => h ⟨e.symm w, hmem, e.apply_symm_apply w⟩,
        e.apply_symm_apply w⟩
    · rintro ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
      exact hu (e.injective heq ▸ hv)
  unfold cutWeight crossWeight
  rw [hcompl, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map]
  rfl

private lemma subtourFeasible_comp_equiv {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] {x : W → W → ℝ} (hx : SubtourFeasible x) (e : U ≃ W) :
    SubtourFeasible (fun u v => x (e u) (e v)) := by
  refine ⟨fun u v => hx.symm (e u) (e v), fun u => hx.diag_zero (e u),
    fun u v => hx.nonneg (e u) (e v), ?_, ?_⟩
  · intro u
    rw [degree, cutWeight_comp_equiv]
    simpa [degree] using hx.degree_two (e u)
  · intro S hSne hSuniv
    rw [cutWeight_comp_equiv]
    refine hx.subtour (S.map e.toEmbedding) hSne.map ?_
    intro h
    apply hSuniv
    ext u
    have hu : e u ∈ S.map e.toEmbedding := h.symm ▸ mem_univ (e u)
    simpa using hu

private lemma objective_comp_equiv {U W : Type*} [Fintype U] [Fintype W]
    (c x : W → W → ℝ) (e : U ≃ W) :
    objective (fun u v => c (e u) (e v)) (fun u v => x (e u) (e v)) = objective c x := by
  unfold objective
  congr 1
  calc
    (∑ u : U, ∑ v : U, c (e u) (e v) * x (e u) (e v)) =
        ∑ u : U, ∑ w : W, c (e u) w * x (e u) w :=
      Finset.sum_congr rfl fun u _ => Equiv.sum_comp e (fun w => c (e u) w * x (e u) w)
    _ = ∑ v : W, ∑ w : W, c v w * x v w :=
      Equiv.sum_comp e (fun v => ∑ w : W, c v w * x v w)

private lemma pathCost_map {U W : Type*} (c : W → W → ℝ) (f : U → W)
    (a : U) (l : List U) (b : U) :
    pathCost c (f a) (l.map f) (f b) = pathCost (fun u v => c (f u) (f v)) a l b := by
  induction l generalizing a with
  | nil => rfl
  | cons u us ih =>
    simp [pathCost, ih u]

/-- With the smaller-case hypothesis on `V`, each counterexample on `W` obstructs each
matching `e : V × Bool ≃ W`.
For each matching, some pair breaks the bound on the rung. -/
theorem exists_violating_pair_of_counterexample_matching [Nontrivial V]
    {W : Type*} [Fintype W] [DecidableEq W]
    (hsmall : ∀ (z : V → V → ℝ), SubtourFeasible z →
      ∀ (d : V → V → ℝ),
        (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
        ∃ r : V, ∃ l : List V, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z)
    {c x : W → W → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (root : W)
    (hce : ∀ t : List W, IsTour root t →
      (4 / 3 : ℝ) * objective c x < pathCost c root t root) :
    ∀ e : V × Bool ≃ W, ∃ i : V,
      4 * x (e (i, false)) (e (i, true)) <
        3 + 4 * imbalance (fun u v => x (e u) (e v)) i + 3 / (Fintype.card V : ℝ) := by
  intro e
  let c' : V × Bool → V × Bool → ℝ := fun u v => c (e u) (e v)
  refine exists_violating_pair_of_counterexample hsmall
    (fun u v => hcsym (e u) (e v))
    (fun u => hzero (e u))
    (fun u v w => hctri (e u) (e v) (e w))
    (subtourFeasible_comp_equiv hx e)
    (e.symm root) ?_
  intro t ht
  have htW : IsTour root (t.map e) := by
    simpa [Equiv.apply_symm_apply] using SelectedCutTours.isTour_map_equiv e.symm ht
  have hcost : pathCost c' (e.symm root) t (e.symm root) = pathCost c root (t.map e) root := by
    simpa [c', Equiv.apply_symm_apply] using (pathCost_map c e (e.symm root) t (e.symm root)).symm
  rw [hcost, objective_comp_equiv c x e]
  exact hce (t.map e) htW

/-- A balanced unit-pair lift of a given table `z` keeps the four-thirds bound
for all metrics and roots.
Each pair of blocks can have a different balanced distribution of its edge weights. -/
theorem exists_tour_four_thirds_of_balanced_unit_lift
    (hcard : 3 ≤ Fintype.card V)
    {z : V → V → ℝ} {x : V × Bool → V × Bool → ℝ}
    (hxsym : ∀ u v, x u v = x v u)
    (hxdiag : ∀ u, x u u = 0)
    (hxnonneg : ∀ u v, 0 ≤ x u v)
    (hpair : ∀ i : V, x (i, false) (i, true) = 1)
    (hb : ∀ i j a b, i ≠ j → x (i, a) (j, b) = x (i, !a) (j, !b))
    (hcol : ∀ i j, i ≠ j → collapsed x i j = z i j)
    (hz : ∀ (r : V) (d : V → V → ℝ),
      (∀ u v, d u v = d v u) → (∀ u, d u u = 0) → (∀ u v w, d u w ≤ d u v + d v w) →
      ∃ l : List V, IsTour r l ∧ pathCost d r l r ≤ (4 / 3 : ℝ) * objective d z) :
    ∀ (root : V × Bool) (c : V × Bool → V × Bool → ℝ),
      (∀ u v, c u v = c v u) → (∀ u, c u u = 0) → (∀ u v w, c u w ≤ c u v + c v w) →
      ∃ t : List (V × Bool), IsTour root t ∧
        pathCost c root t root ≤ (4 / 3 : ℝ) * objective c x := by
  intro root c hcsym hzero hctri
  have hpos : 0 < Fintype.card V := by omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨r₀⟩ := ‹Nonempty V›
  have hobj_eq : objective (meanDist c) z = objective (meanDist c) (collapsed x) := by
    unfold objective
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [meanDist_diag hcsym hzero hctri]
    · rw [hcol i j hij]
  have hpt : ∀ i : V,
      3 + 4 * imbalance x i + 3 / (Fintype.card V : ℝ) ≤ 4 * x (i, false) (i, true) := by
    intro i
    rw [imbalance_eq_zero_of_balanced hb i, hpair i]
    have hcardR : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hposR : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hdiv : 3 / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hposR).mpr hcardR
    linarith
  obtain ⟨l₀, ht₀, hql⟩ := hz r₀ (meanDist c)
    (meanDist_symm hcsym) (meanDist_diag hcsym hzero hctri) (meanDist_triangle hctri)
  exact exists_tour_four_thirds_of_pointwise
    hcsym hzero hctri hxsym hxdiag hxnonneg hobj_eq.le hpt r₀ l₀ ht₀ hql root

end ContractionStep

#print axioms exists_tour_credit_of_quotient_tour
#print axioms exists_contracted_tour_credit
#print axioms min_rung_credit_of_pointwise
#print axioms exists_tour_four_thirds_of_pointwise
#print axioms exists_contracted_four_thirds_of_pointwise
#print axioms exists_violating_pair_of_counterexample
#print axioms exists_violating_pair_of_counterexample_matching
#print axioms exists_tour_four_thirds_of_balanced_unit_lift

end PairMeanCost
