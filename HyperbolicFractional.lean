import FractionalCuts
import CutObjectives
import TourMoments
import HyperbolicMetricSharp

/-!
Sharp local threshold and quantitative stability for the symmetric Held-Karp LP
on four-point hyperbolic metrics.

On clean vertices, four-point `δ`-hyperbolicity with gauge gap `h + 3 * δ < H`
limits the clean cut weight to two.
For a dirty set `D`, the same margin limits the total cut weight to
`2 * D.card + 2`.
If `D` is empty, the cut weight is two at each LP optimum.

On the family `HyperbolicMetricSharp.MetricCity k`, the gauge gap is `3 * δ - η`
with `0 ≤ η ≤ δ`.
The tour point `metricTourPoint k` is LP optimal and gives cut weight `2 * k`.
For `1 ≤ k`, `metricTourPoint k` also has zero-one edge values and valid signed
moments at each level.
At `η = 0` (`h + 3 * δ = H`), this LP optimum gives cut weight `2 * k`.

For `0 < η ≤ δ`, each feasible LP point with additive objective error `e` obeys
`2 * k - e / η ≤ cutWeight x (metricCutSet k)` and
`cutWeight x (metricCutSet k) ≤ 2 * k + 2 * e / (3 * δ - η)`.
At `e = 0`, the cut weight is `2 * k` at each LP optimum.
The same stability bounds hold for tours at each anchor city.
-/

namespace HyperbolicFractional

open FractionalCuts TSPRealTours SelectedCutTours HyperbolicGauge HyperbolicSharp
  HyperbolicMetricSharp
open scoped BigOperators

section UniversalBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In four-point hyperbolic metrics, a gauge gap above `3 * δ` limits clean and total cut weights. -/
theorem four_point_lp_dirty_cut_bounds
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (D S : Finset V) (x : V → V → ℝ)
    (hδ : 0 ≤ δ) (hgap : h + 3 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hfour : ∀ a b c w, a ∉ D → b ∉ D → c ∉ D → (w = r₀ ∨ w ∉ D) →
      d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v ∈ S, ∀ y ∈ S, v ∉ D → y ∉ D → v ≠ y →
      HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u ∉ S, ∀ v ∈ S, u ∉ D → v ∉ D →
      H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (hopt : IsLPOptimum d x) :
    crossWeight x (S \ D) (Sᶜ \ D) ≤ 2 ∧ cutWeight x S ≤ 2 * (D.card : ℝ) + 2 := by
  by_cases hSne : S.Nonempty
  · by_cases hSuniv : S = Finset.univ
    · subst hSuniv
      have hnonneg : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg D.card
      simp only [Finset.compl_univ, Finset.empty_sdiff, cutWeight, crossWeight,
        Finset.sum_empty, Finset.sum_const_zero]
      exact ⟨by norm_num, by linarith⟩
    · refine FractionalCuts.dirty_vertex_cut_bounds hd_symm hopt S D hSne hSuniv ?_
      intro a ha a' ha' b hb b' hb' haa' hbb'
      obtain ⟨haS, haD⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨ha'S, ha'D⟩ := Finset.mem_sdiff.mp ha'
      obtain ⟨hbS, hbD⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hb'S, hb'D⟩ := Finset.mem_sdiff.mp hb'
      have hbS' : b ∉ S := Finset.mem_compl.mp hbS
      have hb'S' : b' ∉ S := Finset.mem_compl.mp hb'S
      let s : V → Bool := fun v => decide (v ∈ S)
      have hex := HyperbolicMetricSharp.four_point_local_exchange d r₀ M δ h H D s hδ hgap
        (fun i j _ _ => hd_symm i j) hfour
        (fun v y hv hy dv dy hvy =>
          hin v (of_decide_eq_true hv) y (of_decide_eq_true hy) dv dy hvy)
        (fun u v hu hv du dv =>
          hcross u (of_decide_eq_false hu) v (of_decide_eq_true hv) du dv)
        (decide_eq_false hbS') (decide_eq_false hb'S')
        (decide_eq_true haS) (decide_eq_true ha'S)
        hbD haD hb'D ha'D hbb' haa'
      rw [add_comm (d a a'), hd_symm a b, hd_symm a' b']
      exact hex
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    have hnonneg : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg D.card
    simp only [Finset.empty_sdiff, cutWeight, crossWeight, Finset.sum_empty]
    exact ⟨by norm_num, by linarith⟩

/-- A `3 * δ` gauge margin gives cut weight two for each LP optimum when all cities are clean. -/
theorem four_point_lp_cut_eq_two
    (d : V → V → ℝ) (r₀ : V) (M δ h H : ℝ)
    (S : Finset V) (x : V → V → ℝ)
    (hδ : 0 ≤ δ) (hgap : h + 3 * δ < H)
    (hd_symm : ∀ i j, d i j = d j i)
    (hfour : ∀ a b c w, d a c + d b w ≤ max (d a b + d c w) (d b c + d a w) + 2 * δ)
    (hin : ∀ v ∈ S, ∀ y ∈ S, v ≠ y → HyperbolicGauge.gauge d r₀ M v y ≤ h)
    (hcross : ∀ u ∉ S, ∀ v ∈ S, H ≤ HyperbolicGauge.gauge d r₀ M u v)
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    (hopt : IsLPOptimum d x) :
    cutWeight x S = 2 := by
  have hbound := four_point_lp_dirty_cut_bounds d r₀ M δ h H ∅ S x hδ hgap hd_symm
    (fun a b c w _ _ _ _ => hfour a b c w)
    (fun v hv y hy _ _ hvy => hin v hv y hy hvy)
    (fun u hu v hv _ _ => hcross u hu v hv)
    hopt
  have hle : cutWeight x S ≤ 2 := by simpa using hbound.2
  exact le_antisymm hle (hopt.1.subtour S hSne hSuniv)

end UniversalBound

section PotentialAndStability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact reduced-cost decomposition of the Held-Karp LP objective against a vertex potential. -/
theorem objective_sub_potential (c x : V → V → ℝ) (p : V → ℝ) (hx : SubtourFeasible x) :
    objective c x - 2 * ∑ v : V, p v =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (c u v - (p u + p v)) * x u v := by
  have h1 : (∑ u : V, ∑ v : V, p u * x u v) = 2 * ∑ u : V, p u := by
    calc
      ∑ u : V, ∑ v : V, p u * x u v = ∑ u : V, p u * (∑ v : V, x u v) :=
        Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
      _ = ∑ u : V, p u * 2 := Finset.sum_congr rfl fun u _ => by rw [hx.row_sum u]
      _ = 2 * ∑ u : V, p u := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have h2 : (∑ u : V, ∑ v : V, p v * x u v) = 2 * ∑ v : V, p v := by
    rw [Finset.sum_comm]
    calc
      ∑ v : V, ∑ u : V, p v * x u v = ∑ v : V, ∑ u : V, p v * x v u :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hx.symm u v]
      _ = 2 * ∑ v : V, p v := h1
  have hpot : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (p u + p v) * x u v = 2 * ∑ v : V, p v := by
    have hsplit : ∀ u v : V, (p u + p v) * x u v = p u * x u v + p v * x u v := fun u v => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  unfold objective
  have hsub : ∀ u v : V, (c u v - (p u + p v)) * x u v = c u v * x u v - (p u + p v) * x u v :=
    fun u v => by ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  linarith

/-- A valid vertex potential gives a lower bound on the Held-Karp LP objective. -/
theorem lp_potential_lower_bound (c x : V → V → ℝ) (p : V → ℝ)
    (hvalid : ∀ u v, u ≠ v → p u + p v ≤ c u v) (hx : SubtourFeasible x) :
    2 * ∑ v : V, p v ≤ objective c x := by
  have hnonneg : 0 ≤ ∑ u : V, ∑ v : V, (c u v - (p u + p v)) * x u v := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    by_cases huv : u = v
    · subst huv; rw [hx.diag_zero u, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (hvalid u v huv)) (hx.nonneg u v)
  have hdiff := objective_sub_potential c x p hx
  linarith

/-- Inner cut set of `MetricCity k`. -/
def metricCutSet (k : ℕ) : Finset (MetricCity k) :=
  Finset.univ.filter fun v => metricCut v = true

/-- Set of non-root outer vertices of `MetricCity k`. -/
def metricOuterSet (k : ℕ) : Finset (MetricCity k) :=
  Finset.univ.filter fun v => isOuter v = true

instance metricCity_nontrivial (k : ℕ) : Nontrivial (MetricCity k) :=
  ⟨⟨.root, .out 0, by simp⟩⟩

private lemma metricCity_card_ge_three {k : ℕ} (hk : 1 ≤ k) :
    3 ≤ Fintype.card (MetricCity k) := by
  rw [metricCity_card]
  omega

/-- LP point of `metricTour k` on `MetricCity k`. -/
noncomputable def metricTourPoint (k : ℕ) : MetricCity k → MetricCity k → ℝ :=
  if hk : 1 ≤ k then
    Classical.choose
      (TourMoments.exists_signed_tour_point (metricCity_card_ge_three hk) (metricTour_isTour k))
  else
    Classical.choose (CutObjectives.tour_point (metricTour_isTour k))

/-- For `1 ≤ k`, `metricTourPoint k` has zero-one edge values. -/
theorem metricTourPoint_zero_one {k : ℕ} (hk : 1 ≤ k) (u v : MetricCity k) :
    metricTourPoint k u v = 0 ∨ metricTourPoint k u v = 1 := by
  have hspec := Classical.choose_spec
    (TourMoments.exists_signed_tour_point (metricCity_card_ge_three hk) (metricTour_isTour k))
  simpa [metricTourPoint, hk] using hspec.1 u v

/-- For `1 ≤ k`, `metricTourPoint k` gives valid signed moments at each level. -/
theorem metricTourPoint_signed {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    LiftedSubtour.Signed d (TourMoments.moment (metricTourPoint k)) := by
  have hspec := Classical.choose_spec
    (TourMoments.exists_signed_tour_point (metricCity_card_ge_three hk) (metricTour_isTour k))
  simpa [metricTourPoint, hk] using hspec.2.1 d

private lemma metricTourPoint_spec (k : ℕ) :
    SubtourFeasible (metricTourPoint k) ∧
    (∀ P : Finset (MetricCity k),
      cutWeight (metricTourPoint k) P =
        (crossing (fun v => decide (v ∈ P)) (MetricCity.root : MetricCity k)
          (metricTour k) MetricCity.root : ℝ)) ∧
    ∀ c : MetricCity k → MetricCity k → ℝ, (∀ u v, c u v = c v u) →
      objective c (metricTourPoint k) = pathCost c MetricCity.root (metricTour k) MetricCity.root := by
  by_cases hk : 1 ≤ k
  · have hspec := Classical.choose_spec
      (TourMoments.exists_signed_tour_point (metricCity_card_ge_three hk) (metricTour_isTour k))
    have h01 : ∀ u v, metricTourPoint k u v = 0 ∨ metricTourPoint k u v = 1 :=
      metricTourPoint_zero_one hk
    have hproj :
        (fun u v => TourMoments.moment (metricTourPoint k) {(u, v)}) = metricTourPoint k := by
      funext u v
      simpa [TourMoments.moment_empty] using TourMoments.moment_insert_one h01 ∅ u v
    have hfeas : SubtourFeasible (metricTourPoint k) :=
      hproj ▸ (metricTourPoint_signed hk 0).projection
    refine ⟨hfeas, ?_, ?_⟩
    · simpa [metricTourPoint, hk] using hspec.2.2.1
    · simpa [metricTourPoint, hk] using hspec.2.2.2
  · have hspec := Classical.choose_spec (CutObjectives.tour_point (metricTour_isTour k))
    simpa [metricTourPoint, hk] using hspec

private lemma metricCutSet_decide (k : ℕ) :
    (fun v : MetricCity k => decide (v ∈ metricCutSet k)) = metricCut := by
  funext v
  simp [metricCutSet]

private lemma metricCutSet_compl (k : ℕ) :
    (metricCutSet k)ᶜ = insert (MetricCity.root : MetricCity k) (metricOuterSet k) := by
  ext v
  cases v <;> simp [metricCutSet, metricOuterSet, metricCut, isOuter]

private lemma sum_metricCity_split {k : ℕ} (f : MetricCity k → ℝ) :
    (∑ v : MetricCity k, f v) =
      f .root + (∑ v ∈ metricOuterSet k, f v) + (∑ v ∈ metricCutSet k, f v) := by
  have hdisj2 : Disjoint (metricCutSet k)ᶜ (metricCutSet k) := disjoint_compl_left
  have hunion : (metricCutSet k)ᶜ ∪ metricCutSet k = Finset.univ := by
    ext v; by_cases hv : v ∈ metricCutSet k <;> simp [hv]
  rw [← hunion, Finset.sum_union hdisj2, metricCutSet_compl,
    Finset.sum_insert (by simp [metricOuterSet, isOuter])]

/-- Degree identity for `cutWeight`, root-inner weight, and outer-outer weight on `MetricCity k`. -/
theorem metricCut_degree_identity (k : ℕ) {x : MetricCity k → MetricCity k → ℝ}
    (hx : SubtourFeasible x) :
    cutWeight x (metricCutSet k) =
      2 * (k : ℝ) +
        2 * crossWeight x {MetricCity.root} (metricCutSet k) -
        crossWeight x (metricOuterSet k) (metricOuterSet k) := by
  have hroot :
      crossWeight x {MetricCity.root} (metricOuterSet k) +
        crossWeight x {MetricCity.root} (metricCutSet k) = 2 := by
    have hdeg := hx.row_sum (MetricCity.root : MetricCity k)
    rw [sum_metricCity_split, hx.diag_zero, zero_add] at hdeg
    simpa [crossWeight] using hdeg
  have houter :
      crossWeight x (metricOuterSet k) {MetricCity.root} +
        crossWeight x (metricOuterSet k) (metricOuterSet k) +
        crossWeight x (metricOuterSet k) (metricCutSet k) = 2 * ((k : ℝ) + 1) := by
    have hsum : (∑ u ∈ metricOuterSet k, ∑ v : MetricCity k, x u v) = 2 * ((k : ℝ) + 1) := by
      calc
        ∑ u ∈ metricOuterSet k, ∑ v : MetricCity k, x u v
            = ∑ _u ∈ metricOuterSet k, (2 : ℝ) :=
              Finset.sum_congr rfl fun u _ => hx.row_sum u
        _ = ((metricOuterSet k).card : ℝ) * 2 := by simp
        _ = 2 * ((k : ℝ) + 1) := by
              rw [show (metricOuterSet k).card = k + 1 from metricCity_outer_card k]
              push_cast; ring
    have hsplit :
        (∑ u ∈ metricOuterSet k, ∑ v : MetricCity k, x u v) =
          crossWeight x (metricOuterSet k) {MetricCity.root} +
            crossWeight x (metricOuterSet k) (metricOuterSet k) +
            crossWeight x (metricOuterSet k) (metricCutSet k) := by
      simp_rw [sum_metricCity_split, Finset.sum_add_distrib]
      simp [crossWeight]
    linarith
  have hcut :
      cutWeight x (metricCutSet k) =
        crossWeight x {MetricCity.root} (metricCutSet k) +
          crossWeight x (metricOuterSet k) (metricCutSet k) := by
    unfold cutWeight
    rw [crossWeight_symm hx.symm, metricCutSet_compl]
    unfold crossWeight
    rw [Finset.sum_insert (by simp [metricOuterSet, isOuter]), Finset.sum_singleton]
  have hsym_ro :
      crossWeight x (metricOuterSet k) {MetricCity.root} =
        crossWeight x {MetricCity.root} (metricOuterSet k) :=
    crossWeight_symm hx.symm _ _
  linarith

/-- Reduced-cost lower bound in terms of root-inner and outer-outer edge weights. -/
theorem metricCost_slack_lower_bound (k : ℕ) {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {x : MetricCity k → MetricCity k → ℝ} (hx : SubtourFeasible x) :
    (3 * δ - η) * crossWeight x {MetricCity.root} (metricCutSet k) +
        η * crossWeight x (metricOuterSet k) (metricOuterSet k) ≤
      objective (metricCost h δ η) x - 2 * ∑ v : MetricCity k, metricPotential h δ η v := by
  let lb : MetricCity k → MetricCity k → ℝ := fun u v =>
    match u, v with
    | .root, .inn _ _ => (3 * δ - η) * x u v
    | .inn _ _, .root => (3 * δ - η) * x u v
    | .out _, .out _ => (2 * η) * x u v
    | _, _ => 0
  have hpt : ∀ u v : MetricCity k,
      lb u v ≤ (metricCost h δ η u v - (metricPotential h δ η u + metricPotential h δ η v)) * x u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [hx.diag_zero u, mul_zero]
      cases u <;> simp [lb, hx.diag_zero]
    · have hvalid := metricPotential_valid (k := k) (h := h) hη hηδ u v huv
      have hge0 :
          0 ≤ (metricCost h δ η u v - (metricPotential h δ η u + metricPotential h δ η v)) * x u v :=
        mul_nonneg (sub_nonneg.mpr hvalid) (hx.nonneg u v)
      cases u with
      | root =>
        cases v with
        | root => exact absurd rfl huv
        | out _ => simpa [lb] using hge0
        | inn _ _ =>
          simp only [lb, metricCost, reduceCtorEq, ↓reduceIte, metricRadius, metricPotential]
          linarith
      | out i =>
        cases v with
        | root => simpa [lb] using hge0
        | out j =>
          simp only [lb, metricCost, if_neg huv, metricPotential]
          linarith
        | inn _ _ => simpa [lb] using hge0
      | inn _ _ =>
        cases v with
        | root =>
          simp only [lb, metricCost, reduceCtorEq, ↓reduceIte, metricRadius, metricPotential]
          linarith
        | out _ => simpa [lb] using hge0
        | inn _ _ => simpa [lb] using hge0
  have hsum_le :
      (∑ u : MetricCity k, ∑ v : MetricCity k, lb u v) ≤
        ∑ u : MetricCity k, ∑ v : MetricCity k,
          (metricCost h δ η u v - (metricPotential h δ η u + metricPotential h δ η v)) * x u v :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
  have hlb_root :
      (∑ v : MetricCity k, lb .root v) =
        (3 * δ - η) * crossWeight x {MetricCity.root} (metricCutSet k) := by
    rw [sum_metricCity_split]
    have ho : ∑ v ∈ metricOuterSet k, lb .root v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        cases v <;> simp [metricOuterSet, isOuter, lb] at hv ⊢
    have hi : ∑ v ∈ metricCutSet k, lb .root v =
        (3 * δ - η) * ∑ v ∈ metricCutSet k, x .root v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      cases v <;> simp [metricCutSet, metricCut, lb] at hv ⊢
    simp [lb, ho, hi, crossWeight]
  have hlb_outer :
      (∑ u ∈ metricOuterSet k, ∑ v : MetricCity k, lb u v) =
        (2 * η) * crossWeight x (metricOuterSet k) (metricOuterSet k) := by
    calc
      ∑ u ∈ metricOuterSet k, ∑ v : MetricCity k, lb u v
          = ∑ u ∈ metricOuterSet k, (2 * η) * ∑ v ∈ metricOuterSet k, x u v := by
            refine Finset.sum_congr rfl fun u hu => ?_
            cases u with
            | root => simp [metricOuterSet, isOuter] at hu
            | inn _ _ => simp [metricOuterSet, isOuter] at hu
            | out i =>
              rw [sum_metricCity_split]
              have hi : ∑ v ∈ metricCutSet k, lb (.out i) v = 0 :=
                Finset.sum_eq_zero fun v hv => by
                  cases v <;> simp [metricCutSet, metricCut, lb] at hv ⊢
              have ho : ∑ v ∈ metricOuterSet k, lb (.out i) v =
                  (2 * η) * ∑ v ∈ metricOuterSet k, x (.out i) v := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v hv => ?_
                cases v <;> simp [metricOuterSet, isOuter, lb] at hv ⊢
              simp [lb, ho, hi]
      _ = (2 * η) * crossWeight x (metricOuterSet k) (metricOuterSet k) := by
            rw [← Finset.mul_sum]; rfl
  have hlb_inner :
      (∑ u ∈ metricCutSet k, ∑ v : MetricCity k, lb u v) =
        (3 * δ - η) * crossWeight x {MetricCity.root} (metricCutSet k) := by
    calc
      ∑ u ∈ metricCutSet k, ∑ v : MetricCity k, lb u v
          = ∑ u ∈ metricCutSet k, (3 * δ - η) * x u .root := by
            refine Finset.sum_congr rfl fun u hu => ?_
            cases u with
            | root => simp [metricCutSet, metricCut] at hu
            | out _ => simp [metricCutSet, metricCut] at hu
            | inn i b =>
              rw [sum_metricCity_split]
              have ho : ∑ v ∈ metricOuterSet k, lb (.inn i b) v = 0 :=
                Finset.sum_eq_zero fun v hv => by
                  cases v <;> simp [metricOuterSet, isOuter, lb] at hv ⊢
              have hi : ∑ v ∈ metricCutSet k, lb (.inn i b) v = 0 :=
                Finset.sum_eq_zero fun v hv => by
                  cases v <;> simp [metricCutSet, metricCut, lb] at hv ⊢
              simp [lb, ho, hi]
      _ = (3 * δ - η) * crossWeight x (metricCutSet k) {MetricCity.root} := by
            rw [← Finset.mul_sum]; simp [crossWeight]
      _ = (3 * δ - η) * crossWeight x {MetricCity.root} (metricCutSet k) := by
            rw [crossWeight_symm hx.symm]
  have hlb_tot :
      (∑ u : MetricCity k, ∑ v : MetricCity k, lb u v) =
        2 * ((3 * δ - η) * crossWeight x {MetricCity.root} (metricCutSet k) +
          η * crossWeight x (metricOuterSet k) (metricOuterSet k)) := by
    rw [sum_metricCity_split (fun u => ∑ v : MetricCity k, lb u v), hlb_root, hlb_outer, hlb_inner]
    ring
  rw [objective_sub_potential (metricCost h δ η) x (metricPotential h δ η) hx]
  linarith

/-- `metricTourPoint k` is optimal for the Held-Karp LP at `0 ≤ η ≤ δ` and gives cut weight `2 * k`. -/
theorem metricTourPoint_optimal (k : ℕ) {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ) :
    IsLPOptimum (metricCost h δ η) (metricTourPoint k) ∧
    objective (metricCost h δ η) (metricTourPoint k) =
      2 * ∑ v : MetricCity k, metricPotential h δ η v ∧
    cutWeight (metricTourPoint k) (metricCutSet k) = 2 * (k : ℝ) := by
  obtain ⟨hfeas, hcut_all, hobj_all⟩ := metricTourPoint_spec k
  obtain ⟨_, hcross, hcost, _⟩ := metricTour_optimal k (h := h) hη hηδ
  have hobj : objective (metricCost h δ η) (metricTourPoint k) =
      2 * ∑ v : MetricCity k, metricPotential h δ η v := by
    rw [hobj_all (metricCost h δ η) (metricCost_symm h δ η), hcost, metricPotential_sum]
  have hopt : IsLPOptimum (metricCost h δ η) (metricTourPoint k) := by
    refine ⟨hfeas, fun x' hx' => ?_⟩
    rw [hobj]
    exact lp_potential_lower_bound (metricCost h δ η) x' (metricPotential h δ η)
      (metricPotential_valid hη hηδ) hx'
  have hcut : cutWeight (metricTourPoint k) (metricCutSet k) = 2 * (k : ℝ) := by
    rw [hcut_all (metricCutSet k), metricCutSet_decide, hcross]
    push_cast
    ring
  exact ⟨hopt, hobj, hcut⟩

private lemma metricCost_lp_optimum_val (k : ℕ) {h δ η : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ)
    {xopt : MetricCity k → MetricCity k → ℝ} (hopt : IsLPOptimum (metricCost h δ η) xopt) :
    objective (metricCost h δ η) xopt = 2 * ∑ v : MetricCity k, metricPotential h δ η v := by
  obtain ⟨ht_opt, ht_obj, _⟩ := metricTourPoint_optimal k (h := h) hη hηδ
  exact le_antisymm (by rw [← ht_obj]; exact hopt.2 _ ht_opt.1)
    (lp_potential_lower_bound (metricCost h δ η) xopt (metricPotential h δ η)
      (metricPotential_valid hη hηδ) hopt.1)

/-- Quantitative stability of LP cut weight on `MetricCity k` for `0 < η ≤ δ`. -/
theorem metricCost_lp_cut_stability (k : ℕ) {h δ η e : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    {x xopt : MetricCity k → MetricCity k → ℝ}
    (hx : SubtourFeasible x) (hopt : IsLPOptimum (metricCost h δ η) xopt)
    (herr : objective (metricCost h δ η) x ≤ objective (metricCost h δ η) xopt + e) :
    2 * (k : ℝ) - e / η ≤ cutWeight x (metricCutSet k) ∧
    cutWeight x (metricCutSet k) ≤ 2 * (k : ℝ) + 2 * e / (3 * δ - η) := by
  have hoptval := metricCost_lp_optimum_val k (le_of_lt hη) hηδ hopt
  have hslack := metricCost_slack_lower_bound k (h := h) (le_of_lt hη) hηδ hx
  have hdeg := metricCut_degree_identity k hx
  have hri0 : 0 ≤ crossWeight x {MetricCity.root} (metricCutSet k) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hx.nonneg u v
  have hoo0 : 0 ≤ crossWeight x (metricOuterSet k) (metricOuterSet k) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hx.nonneg u v
  have h3d : 0 < 3 * δ - η := by linarith
  have hsum_le_e :
      (3 * δ - η) * crossWeight x {MetricCity.root} (metricCutSet k) +
        η * crossWeight x (metricOuterSet k) (metricOuterSet k) ≤ e := by
    linarith
  have hoo_le : crossWeight x (metricOuterSet k) (metricOuterSet k) ≤ e / η := by
    rw [le_div_iff₀ hη]
    nlinarith
  have hri_le : crossWeight x {MetricCity.root} (metricCutSet k) ≤ e / (3 * δ - η) := by
    rw [le_div_iff₀ h3d]
    nlinarith
  have hmul : 2 * (e / (3 * δ - η)) = 2 * e / (3 * δ - η) := by ring
  constructor <;> linarith

/-- The cut weight is `2 * k` at each LP optimum on `MetricCity k` for `0 < η ≤ δ`. -/
theorem metricCost_every_lp_optimum_cut (k : ℕ) {h δ η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    {x : MetricCity k → MetricCity k → ℝ} (hopt : IsLPOptimum (metricCost h δ η) x) :
    cutWeight x (metricCutSet k) = 2 * (k : ℝ) := by
  have hstab := metricCost_lp_cut_stability k (h := h) (e := 0) hη hηδ hopt.1 hopt (by linarith)
  simp only [zero_div, mul_zero, sub_zero, add_zero] at hstab
  exact le_antisymm hstab.2 hstab.1

omit [Fintype V] in
private lemma exists_rotated_tour_cost {r₀ r : V} {l₀ : List V} (c : V → V → ℝ)
    (ht₀ : IsTour r₀ l₀) :
    ∃ l : List V, IsTour r l ∧ pathCost c r l r = pathCost c r₀ l₀ r₀ := by
  by_cases hrr : r = r₀
  · subst hrr; exact ⟨l₀, ht₀, rfl⟩
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem ((ht₀.2.2 r).resolve_left hrr)
    refine ⟨q ++ r₀ :: p, ?_, (SelectedCutTours.rotate_cost c r₀ r p q).symm⟩
    have hd : (r₀ :: (p ++ r :: q)).Nodup := List.nodup_cons.mpr ⟨ht₀.2.1, ht₀.1⟩
    have hp : (r₀ :: (p ++ r :: q)).Perm (r :: (q ++ r₀ :: p)) := by
      change ((r₀ :: p) ++ (r :: q)).Perm ((r :: q) ++ (r₀ :: p))
      exact List.perm_append_comm
    obtain ⟨hno, hl⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hd)
    exact ⟨hl, hno, fun v => List.mem_cons.mp (hp.mem_iff.mp (List.mem_cons.mpr (ht₀.2.2 v)))⟩

/-- Quantitative stability of tour crossings on `MetricCity k` for `0 < η ≤ δ` and each anchor `r`. -/
theorem metricCost_tour_crossing_stability (k : ℕ) {h δ η e : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (r : MetricCity k) (l lopt : List (MetricCity k))
    (ht : IsTour r l) (htopt : IsTour r lopt)
    (hopt : ∀ l' : List (MetricCity k), IsTour r l' →
      pathCost (metricCost h δ η) r lopt r ≤ pathCost (metricCost h δ η) r l' r)
    (herr : pathCost (metricCost h δ η) r l r ≤ pathCost (metricCost h δ η) r lopt r + e) :
    2 * (k : ℝ) - e / η ≤ (crossing metricCut r l r : ℝ) ∧
    (crossing metricCut r l r : ℝ) ≤ 2 * (k : ℝ) + 2 * e / (3 * δ - η) := by
  obtain ⟨x, hx, hcut, hobj⟩ := CutObjectives.tour_point ht
  obtain ⟨xopt, hxopt, _, hobj_opt⟩ := CutObjectives.tour_point htopt
  obtain ⟨t, ht_tour, ht_cost⟩ :=
    exists_rotated_tour_cost (metricCost h δ η) (r := r) (metricTour_isTour k)
  obtain ⟨_, _, hcost_root, _⟩ := metricTour_optimal k (h := h) (le_of_lt hη) hηδ
  have hopt_le : pathCost (metricCost h δ η) r lopt r ≤
      2 * ∑ v : MetricCity k, metricPotential h δ η v := by
    calc
      pathCost (metricCost h δ η) r lopt r ≤ pathCost (metricCost h δ η) r t r := hopt t ht_tour
      _ = pathCost (metricCost h δ η) MetricCity.root (metricTour k) MetricCity.root := ht_cost
      _ = 2 * ∑ v : MetricCity k, metricPotential h δ η v := by rw [hcost_root, metricPotential_sum]
  have hlp_opt : IsLPOptimum (metricCost h δ η) xopt := by
    refine ⟨hxopt, fun x' hx' => ?_⟩
    rw [hobj_opt (metricCost h δ η) (metricCost_symm h δ η)]
    exact le_trans hopt_le
      (lp_potential_lower_bound (metricCost h δ η) x' (metricPotential h δ η)
        (metricPotential_valid (le_of_lt hη) hηδ) hx')
  have herr_lp :
      objective (metricCost h δ η) x ≤ objective (metricCost h δ η) xopt + e := by
    rw [hobj (metricCost h δ η) (metricCost_symm h δ η),
      hobj_opt (metricCost h δ η) (metricCost_symm h δ η)]
    exact herr
  have hstab := metricCost_lp_cut_stability k (h := h) hη hηδ hx hlp_opt herr_lp
  rwa [hcut (metricCutSet k), metricCutSet_decide] at hstab

/-- Full LP sharpness on `MetricCity k` for `0 ≤ η ≤ δ`, with an optimal witness and uniqueness. -/
theorem metric_lp_family_sharp (k : ℕ) (hk : 1 ≤ k) {h δ η : ℝ}
    (hh : 0 < h) (hη : 0 ≤ η) (hηδ : η ≤ δ) (hδh : δ + η ≤ h) :
    (metricCutSet k).Nonempty ∧
    metricCutSet k ≠ Finset.univ ∧
    (∀ x y z : MetricCity k, metricCost h δ η x z ≤ metricCost h δ η x y + metricCost h δ η y z) ∧
    (∀ a b c w : MetricCity k, metricCost h δ η a c + metricCost h δ η b w ≤
      max (metricCost h δ η a b + metricCost h δ η c w)
        (metricCost h δ η b c + metricCost h δ η a w) + 2 * δ) ∧
    (∀ v ∈ metricCutSet k, ∀ y ∈ metricCutSet k,
      HyperbolicGauge.gauge (metricCost h δ η) .root (metricRadius h δ) v y ≤ h) ∧
    (∀ u ∉ metricCutSet k, ∀ v ∈ metricCutSet k,
      h + (3 * δ - η) ≤ HyperbolicGauge.gauge (metricCost h δ η) .root (metricRadius h δ) u v) ∧
    IsLPOptimum (metricCost h δ η) (metricTourPoint k) ∧
    cutWeight (metricTourPoint k) (metricCutSet k) = 2 * (k : ℝ) ∧
    (0 < η → ∀ x : MetricCity k → MetricCity k → ℝ,
      IsLPOptimum (metricCost h δ η) x → cutWeight x (metricCutSet k) = 2 * (k : ℝ)) := by
  obtain ⟨hopt, _, hcut⟩ := metricTourPoint_optimal k (h := h) hη hηδ
  refine ⟨⟨left ⟨0, by omega⟩, by simp [metricCutSet, metricCut]⟩,
    fun huniv => by
      have hr : (MetricCity.root : MetricCity k) ∈ metricCutSet k := by
        rw [huniv]; exact Finset.mem_univ _
      simp [metricCutSet, metricCut] at hr,
    metricCost_triangle hη hηδ hδh,
    metricCost_four_point (le_of_lt hh) hη hηδ,
    fun v hv y hy => metricCost_gauge_inside (le_of_lt hh)
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hy).2,
    fun u hu v hv => metricCost_gauge_cross hη hηδ
      (by
        have hnot : ¬ metricCut u = true :=
          fun ht => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ht⟩)
        cases hcu : metricCut u <;> simp_all)
      (Finset.mem_filter.mp hv).2,
    hopt, hcut,
    fun hηpos _ hxopt => metricCost_every_lp_optimum_cut k hηpos hηδ hxopt⟩

/-- At equality `h + 3 * δ = H` (`η = 0`), `metricTourPoint k` is LP optimal and gives cut weight `2 * k`. -/
theorem metric_lp_sharp_at_equality (k : ℕ) (hk : 1 ≤ k) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hδh : δ ≤ h) :
    (metricCutSet k).Nonempty ∧
    metricCutSet k ≠ Finset.univ ∧
    (∀ x y z : MetricCity k, metricCost h δ 0 x z ≤ metricCost h δ 0 x y + metricCost h δ 0 y z) ∧
    (∀ a b c w : MetricCity k, metricCost h δ 0 a c + metricCost h δ 0 b w ≤
      max (metricCost h δ 0 a b + metricCost h δ 0 c w)
        (metricCost h δ 0 b c + metricCost h δ 0 a w) + 2 * δ) ∧
    (∀ v ∈ metricCutSet k, ∀ y ∈ metricCutSet k,
      HyperbolicGauge.gauge (metricCost h δ 0) .root (metricRadius h δ) v y ≤ h) ∧
    (∀ u ∉ metricCutSet k, ∀ v ∈ metricCutSet k,
      h + 3 * δ ≤ HyperbolicGauge.gauge (metricCost h δ 0) .root (metricRadius h δ) u v) ∧
    IsLPOptimum (metricCost h δ 0) (metricTourPoint k) ∧
    cutWeight (metricTourPoint k) (metricCutSet k) = 2 * (k : ℝ) := by
  obtain ⟨hne, huniv, htri, h4, hin, hcross, hopt, hcut, _⟩ :=
    metric_lp_family_sharp k hk hh (le_refl 0) hδ (by linarith only [hδh])
  refine ⟨hne, huniv, htri, h4, hin, fun u hu v hv => ?_, hopt, hcut⟩
  linarith [hcross u hu v hv]

end PotentialAndStability

#print axioms four_point_lp_dirty_cut_bounds
#print axioms four_point_lp_cut_eq_two
#print axioms objective_sub_potential
#print axioms lp_potential_lower_bound
#print axioms metricCut_degree_identity
#print axioms metricCost_slack_lower_bound
#print axioms metricTourPoint_zero_one
#print axioms metricTourPoint_signed
#print axioms metricTourPoint_optimal
#print axioms metricCost_lp_cut_stability
#print axioms metricCost_every_lp_optimum_cut
#print axioms metricCost_tour_crossing_stability
#print axioms metric_lp_family_sharp
#print axioms metric_lp_sharp_at_equality

end HyperbolicFractional
