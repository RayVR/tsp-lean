import PairCutReduction
import PairMeanDP
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Pair transport limits and non-unit rung contraction

The minimum mean cost of the two matchings gives a metric on pairs.
The cost of this metric on the quotient includes a term for unequal endpoint masses.
A tour on the quotient gives a tour on the initial set of cities with an explicit cost bound.
-/

namespace PairMeanCost

open Finset FractionalCuts TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The minimum mean cost of the two matchings between pairs `i` and `j`. -/
noncomputable def meanDist (c : V × Bool → V × Bool → ℝ) (i j : V) : ℝ :=
  min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
    ((c (i, false) (j, true) + c (i, true) (j, false)) / 2)

/-- The total edge weight between two different pairs `i` and `j`, with zero on the diagonal. -/
noncomputable def collapsed (x : V × Bool → V × Bool → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else ∑ a : Bool, ∑ b : Bool, x (i, a) (j, b)

/-- The total marginal imbalance at pair `i` across all other pairs `j`. -/
noncomputable def imbalance (x : V × Bool → V × Bool → ℝ) (i : V) : ℝ :=
  ∑ j ∈ univ.erase i, |(∑ b : Bool, x (i, false) (j, b)) - collapsed x i j / 2|

section MetricProperties

omit [Fintype V] [DecidableEq V] in
private lemma cost_nonneg {c : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u)
    (hdiag : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (u v : V × Bool) : 0 ≤ c u v := by
  linarith [htri u v u, hdiag u, hsym u v]

omit [Fintype V] [DecidableEq V] in
/-- The mean pair distance is symmetric for a symmetric cost `c`. -/
theorem meanDist_symm {c : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u) (i j : V) :
    meanDist c i j = meanDist c j i := by
  unfold meanDist
  congr 1
  · rw [hsym (i, false) (j, false), hsym (i, true) (j, true)]
  · rw [hsym (i, false) (j, true), hsym (i, true) (j, false), add_comm]

omit [Fintype V] [DecidableEq V] in
/-- The mean pair distance is nonnegative for a symmetric zero-diagonal metric `c`. -/
theorem meanDist_nonneg {c : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u)
    (hdiag : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (i j : V) : 0 ≤ meanDist c i j := by
  unfold meanDist
  refine le_min ?_ ?_
  · linarith [cost_nonneg hsym hdiag htri (i, false) (j, false),
      cost_nonneg hsym hdiag htri (i, true) (j, true)]
  · linarith [cost_nonneg hsym hdiag htri (i, false) (j, true),
      cost_nonneg hsym hdiag htri (i, true) (j, false)]

omit [Fintype V] [DecidableEq V] in
/-- The mean pair distance is zero on the diagonal for a symmetric zero-diagonal metric `c`. -/
theorem meanDist_diag {c : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u)
    (hdiag : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (i : V) : meanDist c i i = 0 := by
  unfold meanDist
  rw [hdiag (i, false), hdiag (i, true)]
  have hnonneg : 0 ≤ (c (i, false) (i, true) + c (i, true) (i, false)) / 2 := by
    linarith [cost_nonneg hsym hdiag htri (i, false) (i, true),
      cost_nonneg hsym hdiag htri (i, true) (i, false)]
  simpa using min_eq_left hnonneg

omit [Fintype V] [DecidableEq V] in
/-- The mean pair distance obeys the triangle inequality when `c` obeys the triangle inequality. -/
theorem meanDist_triangle {c : V × Bool → V × Bool → ℝ}
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (i j k : V) :
    meanDist c i k ≤ meanDist c i j + meanDist c j k := by
  unfold meanDist
  rcases le_total
      ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
      ((c (i, false) (j, true) + c (i, true) (j, false)) / 2) with hij | hij <;>
    rcases le_total
      ((c (j, false) (k, false) + c (j, true) (k, true)) / 2)
      ((c (j, false) (k, true) + c (j, true) (k, false)) / 2) with hjk | hjk
  · rw [min_eq_left hij, min_eq_left hjk]
    refine le_trans (min_le_left _ _) ?_
    linarith [htri (i, false) (j, false) (k, false), htri (i, true) (j, true) (k, true)]
  · rw [min_eq_left hij, min_eq_right hjk]
    refine le_trans (min_le_right _ _) ?_
    linarith [htri (i, false) (j, false) (k, true), htri (i, true) (j, true) (k, false)]
  · rw [min_eq_right hij, min_eq_left hjk]
    refine le_trans (min_le_right _ _) ?_
    linarith [htri (i, false) (j, true) (k, true), htri (i, true) (j, false) (k, false)]
  · rw [min_eq_right hij, min_eq_right hjk]
    refine le_trans (min_le_left _ _) ?_
    linarith [htri (i, false) (j, true) (k, false), htri (i, true) (j, false) (k, true)]

end MetricProperties

section CollapsedAndImbalance

omit [Fintype V] in
lemma collapsed_diag (x : V × Bool → V × Bool → ℝ) (i : V) :
    collapsed x i i = 0 := by
  simp [collapsed]

omit [Fintype V] in
lemma collapsed_symm {x : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, x u v = x v u) (i j : V) :
    collapsed x i j = collapsed x j i := by
  unfold collapsed
  by_cases h : i = j
  · subst h
    simp
  · have hji : j ≠ i := Ne.symm h
    simp only [h, hji, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hsym (i, a) (j, b)

/-- The imbalance at each pair is nonnegative. -/
theorem imbalance_nonneg (x : V × Bool → V × Bool → ℝ) (i : V) :
    0 ≤ imbalance x i := by
  exact Finset.sum_nonneg fun j _ => abs_nonneg _

/-- Balanced bundles have zero imbalance at each pair. -/
theorem imbalance_eq_zero_of_balanced {x : V × Bool → V × Bool → ℝ}
    (hb : ∀ i j a b, i ≠ j → x (i, a) (j, b) = x (i, !a) (j, !b)) (i : V) :
    imbalance x i = 0 := by
  unfold imbalance
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have h00 : x (i, false) (j, false) = x (i, true) (j, true) := by
    simpa using hb i j false false hij
  have h01 : x (i, false) (j, true) = x (i, true) (j, false) := by
    simpa using hb i j false true hij
  simp only [collapsed, hij, ↓reduceIte, Fintype.sum_bool]
  rw [h00, h01]
  rw [show x (i, true) (j, false) + x (i, true) (j, true) -
      (x (i, true) (j, true) + x (i, true) (j, false) +
        (x (i, true) (j, false) + x (i, true) (j, true))) / 2 = 0 by ring, abs_zero]

private lemma pair_external_sum {x : V × Bool → V × Bool → ℝ}
    (hx : SubtourFeasible x) (i : V) (a : Bool) :
    ∑ j ∈ univ.erase i, ∑ b : Bool, x (i, a) (j, b) = 2 - x (i, false) (i, true) := by
  have hrow := hx.row_sum (i, a)
  rw [Fintype.sum_prod_type] at hrow
  rw [← Finset.add_sum_erase univ (fun j => ∑ b : Bool, x (i, a) (j, b)) (mem_univ i)] at hrow
  have hdiagTerm : (∑ b : Bool, x (i, a) (i, b)) = x (i, false) (i, true) := by
    cases a
    · simp [Fintype.sum_bool, hx.diag_zero]
    · simp [Fintype.sum_bool, hx.diag_zero, hx.symm (i, true) (i, false)]
  linarith

/-- For a subtour-feasible table, the imbalance at pair `i` is equal to or less than
`2 - x (i, false) (i, true)`. -/
theorem imbalance_le_two_sub_rung {x : V × Bool → V × Bool → ℝ}
    (hx : SubtourFeasible x) (i : V) :
    imbalance x i ≤ 2 - x (i, false) (i, true) := by
  unfold imbalance
  have hterm : ∀ j ∈ univ.erase i,
      |(∑ b : Bool, x (i, false) (j, b)) - collapsed x i j / 2| ≤ collapsed x i j / 2 := by
    intro j hj
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    have hr0 : 0 ≤ ∑ b : Bool, x (i, false) (j, b) :=
      Finset.sum_nonneg fun b _ => hx.nonneg (i, false) (j, b)
    have hr1 : 0 ≤ ∑ b : Bool, x (i, true) (j, b) :=
      Finset.sum_nonneg fun b _ => hx.nonneg (i, true) (j, b)
    have hcol : collapsed x i j =
        (∑ b : Bool, x (i, false) (j, b)) + ∑ b : Bool, x (i, true) (j, b) := by
      simp [collapsed, hij, Fintype.sum_bool, add_comm]
    rw [abs_le]
    constructor <;> linarith
  have hsum_col : ∑ j ∈ univ.erase i, collapsed x i j = 4 - 2 * x (i, false) (i, true) := by
    have hsplit : ∑ j ∈ univ.erase i, collapsed x i j =
        (∑ j ∈ univ.erase i, ∑ b : Bool, x (i, false) (j, b)) +
          ∑ j ∈ univ.erase i, ∑ b : Bool, x (i, true) (j, b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      simp [collapsed, hij, Fintype.sum_bool, add_comm]
    rw [hsplit, pair_external_sum hx i false, pair_external_sum hx i true]
    ring
  calc
    ∑ j ∈ univ.erase i, |(∑ b : Bool, x (i, false) (j, b)) - collapsed x i j / 2|
        ≤ ∑ j ∈ univ.erase i, collapsed x i j / 2 := Finset.sum_le_sum hterm
    _ = (∑ j ∈ univ.erase i, collapsed x i j) / 2 := (Finset.sum_div _ _ _).symm
    _ = 2 - x (i, false) (i, true) := by rw [hsum_col]; ring

/-- For a subtour-feasible table with unit rungs, each imbalance is equal to or less than `1`. -/
theorem imbalance_le_one {x : V × Bool → V × Bool → ℝ}
    (hx : SubtourFeasible x)
    (hpair : ∀ i, x (i, false) (i, true) = 1) (i : V) :
    imbalance x i ≤ 1 := by
  linarith [imbalance_le_two_sub_rung hx i, hpair i]

end CollapsedAndImbalance

section ObjectiveSplit

private lemma objective_split {c x : V × Bool → V × Bool → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hxsym : ∀ u v, x u v = x v u)
    (hxdiag : ∀ u, x u u = 0) :
    objective c x =
      (∑ i : V, x (i, false) (i, true) * c (i, false) (i, true)) +
        (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ univ.erase i,
          ∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b) := by
  unfold objective
  have hprod :
      (∑ u : V × Bool, ∑ v : V × Bool, c u v * x u v) =
        ∑ i : V, ∑ j : V, ∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hprod]
  have hsplit : ∀ i : V,
      (∑ j : V, ∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b)) =
        2 * (x (i, false) (i, true) * c (i, false) (i, true)) +
          ∑ j ∈ univ.erase i, ∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b) := by
    intro i
    rw [← Finset.add_sum_erase univ
      (fun j => ∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b)) (mem_univ i)]
    congr 1
    simp only [Fintype.sum_bool, hxdiag, mul_zero, zero_add, add_zero]
    rw [hxsym (i, true) (i, false), hcsym (i, true) (i, false)]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma objective_meanDist_collapsed (c x : V × Bool → V × Bool → ℝ) :
    objective (meanDist c) (collapsed x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ univ.erase i, meanDist c i j * collapsed x i j := by
  unfold objective
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase univ (fun j => meanDist c i j * collapsed x i j) (mem_univ i)]
  simp [collapsed_diag]

end ObjectiveSplit

section TransportBound

private lemma shift_rows_down {c00 c01 c10 c11 p x00 x01 x10 x11 : ℝ}
    (hx00 : 0 ≤ x00) (hx01 : 0 ≤ x01) (hx10 : 0 ≤ x10) (hx11 : 0 ≤ x11)
    (h10 : c10 ≤ c00 + p) (h11 : c11 ≤ c01 + p)
    (hge : (x00 + x01 + x10 + x11) / 2 ≤ x00 + x01) :
    ∃ z00 z01 z10 z11 : ℝ,
      0 ≤ z00 ∧ 0 ≤ z01 ∧ 0 ≤ z10 ∧ 0 ≤ z11 ∧
      z00 + z01 = (x00 + x01 + x10 + x11) / 2 ∧
      z10 + z11 = (x00 + x01 + x10 + x11) / 2 ∧
      z00 + z10 = x00 + x10 ∧
      z01 + z11 = x01 + x11 ∧
      c00 * z00 + c01 * z01 + c10 * z10 + c11 * z11 ≤
        c00 * x00 + c01 * x01 + c10 * x10 + c11 * x11 +
          ((x00 + x01) - (x00 + x01 + x10 + x11) / 2) * p := by
  let d := (x00 + x01) - (x00 + x01 + x10 + x11) / 2
  let v0 := min x00 d
  let v1 := d - v0
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd_le : d ≤ x00 + x01 := by dsimp [d]; linarith
  have hv0_nonneg : 0 ≤ v0 := le_min hx00 hd
  have hv0_le_x : v0 ≤ x00 := min_le_left _ _
  have hv0_le_d : v0 ≤ d := min_le_right _ _
  have hv1_nonneg : 0 ≤ v1 := by dsimp [v1]; linarith
  have hv1_le_x : v1 ≤ x01 := by
    dsimp [v1, v0]
    rcases le_total x00 d with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  refine ⟨x00 - v0, x01 - v1, x10 + v0, x11 + v1,
    by linarith, by linarith, by linarith, by linarith,
    by dsimp [v1, d]; linarith, by dsimp [v1, d]; linarith,
    by linarith, by linarith, ?_⟩
  have hstep0 : v0 * (c10 - c00) ≤ v0 * p :=
    mul_le_mul_of_nonneg_left (by linarith) hv0_nonneg
  have hstep1 : v1 * (c11 - c01) ≤ v1 * p :=
    mul_le_mul_of_nonneg_left (by linarith) hv1_nonneg
  dsimp [v1, d] at hstep1 ⊢
  linarith

private lemma row_balance_shift {c00 c01 c10 c11 p x00 x01 x10 x11 : ℝ}
    (hx00 : 0 ≤ x00) (hx01 : 0 ≤ x01) (hx10 : 0 ≤ x10) (hx11 : 0 ≤ x11)
    (h00 : c00 ≤ c10 + p) (h10 : c10 ≤ c00 + p)
    (h01 : c01 ≤ c11 + p) (h11 : c11 ≤ c01 + p) :
    ∃ z00 z01 z10 z11 : ℝ,
      0 ≤ z00 ∧ 0 ≤ z01 ∧ 0 ≤ z10 ∧ 0 ≤ z11 ∧
      z00 + z01 = (x00 + x01 + x10 + x11) / 2 ∧
      z10 + z11 = (x00 + x01 + x10 + x11) / 2 ∧
      z00 + z10 = x00 + x10 ∧
      z01 + z11 = x01 + x11 ∧
      c00 * z00 + c01 * z01 + c10 * z10 + c11 * z11 ≤
        c00 * x00 + c01 * x01 + c10 * x10 + c11 * x11 +
          |(x00 + x01) - (x00 + x01 + x10 + x11) / 2| * p := by
  rcases le_total ((x00 + x01 + x10 + x11) / 2) (x00 + x01) with hge | hle
  · obtain ⟨z00, z01, z10, z11, hz⟩ :=
      shift_rows_down hx00 hx01 hx10 hx11 h10 h11 hge
    refine ⟨z00, z01, z10, z11, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
      hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    exact hz.2.2.2.2.2.2.2.2
  · have hge' : (x10 + x11 + x00 + x01) / 2 ≤ x10 + x11 := by linarith
    obtain ⟨z10, z11, z00, z01, hz⟩ :=
      shift_rows_down hx10 hx11 hx00 hx01 h00 h01 hge'
    refine ⟨z00, z01, z10, z11, hz.2.2.1, hz.2.2.2.1, hz.1, hz.2.1,
      by linarith [hz.2.2.2.2.2.1], by linarith [hz.2.2.2.2.1],
      by linarith [hz.2.2.2.2.2.2.1], by linarith [hz.2.2.2.2.2.2.2.1], ?_⟩
    rw [abs_of_nonpos (by linarith)]
    have heq : -((x00 + x01) - (x00 + x01 + x10 + x11) / 2) =
        (x10 + x11) - (x10 + x11 + x00 + x01) / 2 := by ring
    rw [heq]
    linarith [hz.2.2.2.2.2.2.2.2]

omit [Fintype V] in
/-- Local two-by-two transport limit between two different pairs `i` and `j`. -/
theorem pair_coupling_bound {c x : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hnonneg : ∀ u v, 0 ≤ x u v)
    {i j : V} (hij : i ≠ j) :
    meanDist c i j * collapsed x i j ≤
      (∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b)) +
        |(∑ b : Bool, x (i, false) (j, b)) - collapsed x i j / 2| * c (i, false) (i, true) +
        |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true) := by
  let c00 := c (i, false) (j, false)
  let c01 := c (i, false) (j, true)
  let c10 := c (i, true) (j, false)
  let c11 := c (i, true) (j, true)
  let x00 := x (i, false) (j, false)
  let x01 := x (i, false) (j, true)
  let x10 := x (i, true) (j, false)
  let x11 := x (i, true) (j, true)
  let pi := c (i, false) (i, true)
  let pj := c (j, false) (j, true)
  have hi00 : c00 ≤ c10 + pi := by
    linarith [htri (i, false) (i, true) (j, false)]
  have hi10 : c10 ≤ c00 + pi := by
    have h := htri (i, true) (i, false) (j, false)
    rw [hsym (i, true) (i, false)] at h
    linarith
  have hi01 : c01 ≤ c11 + pi := by
    linarith [htri (i, false) (i, true) (j, true)]
  have hi11 : c11 ≤ c01 + pi := by
    have h := htri (i, true) (i, false) (j, true)
    rw [hsym (i, true) (i, false)] at h
    linarith
  have hj00 : c00 ≤ c01 + pj := by
    have h := htri (i, false) (j, true) (j, false)
    rw [hsym (j, true) (j, false)] at h
    linarith
  have hj01 : c01 ≤ c00 + pj := by
    linarith [htri (i, false) (j, false) (j, true)]
  have hj10 : c10 ≤ c11 + pj := by
    have h := htri (i, true) (j, true) (j, false)
    rw [hsym (j, true) (j, false)] at h
    linarith
  have hj11 : c11 ≤ c10 + pj := by
    linarith [htri (i, true) (j, false) (j, true)]
  obtain ⟨z00, z01, z10, z11, hz00, hz01, hz10, hz11, hzr0, hzr1, hzc0, hzc1, hzcost⟩ :=
    row_balance_shift (hnonneg (i, false) (j, false)) (hnonneg (i, false) (j, true))
      (hnonneg (i, true) (j, false)) (hnonneg (i, true) (j, true))
      hi00 hi10 hi01 hi11
  obtain ⟨y00, y10, y01, y11, hy00, hy10, hy01, hy11, hyc0, hyc1, hyr0, hyr1, hycost⟩ :=
    row_balance_shift hz00 hz10 hz01 hz11 hj00 hj01 hj10 hj11
  have hS : x00 + x01 + x10 + x11 = z00 + z10 + z01 + z11 := by linarith
  have hy00_eq : y00 = y11 := by linarith
  have hy01_eq : y01 = y10 := by linarith
  have hS_y : x00 + x01 + x10 + x11 = 2 * y00 + 2 * y01 := by linarith
  have hm0 : meanDist c i j ≤ (c00 + c11) / 2 := min_le_left _ _
  have hm1 : meanDist c i j ≤ (c01 + c10) / 2 := min_le_right _ _
  have hmean_y : meanDist c i j * (x00 + x01 + x10 + x11) ≤
      c00 * y00 + c01 * y01 + c10 * y10 + c11 * y11 := by
    rw [hS_y, ← hy00_eq, ← hy01_eq]
    nlinarith
  have hcol_eq : collapsed x i j = x00 + x01 + x10 + x11 := by
    simp only [collapsed, hij, ↓reduceIte, Fintype.sum_bool, x00, x01, x10, x11]
    ring
  have hrow0_eq : (∑ b : Bool, x (i, false) (j, b)) = x00 + x01 := by
    simp only [Fintype.sum_bool, x00, x01]
    ring
  have hcol0_eq : (∑ a : Bool, x (i, a) (j, false)) = x00 + x10 := by
    simp only [Fintype.sum_bool, x00, x10]
    ring
  have hsum_eq : (∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b)) =
      c00 * x00 + c01 * x01 + c10 * x10 + c11 * x11 := by
    simp only [Fintype.sum_bool, c00, c01, c10, c11, x00, x01, x10, x11]
    ring
  rw [hcol_eq, hrow0_eq, hcol0_eq, hsum_eq]
  have habs_eq : |(z00 + z10) - (z00 + z10 + z01 + z11) / 2| =
      |(x00 + x10) - (x00 + x01 + x10 + x11) / 2| := by
    rw [← hS, hzc0]
  rw [habs_eq] at hycost
  linarith

private lemma sum_col_imbalance_eq {c x : V × Bool → V × Bool → ℝ}
    (hxsym : ∀ u v, x u v = x v u) :
    (∑ i : V, ∑ j ∈ univ.erase i,
        |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true)) =
      ∑ i : V, imbalance x i * c (i, false) (i, true) := by
  have hite : ∀ i : V,
      (∑ j ∈ univ.erase i,
          |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true)) =
        ∑ j : V, if j = i then 0 else
          |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true) := by
    intro i
    rw [← Finset.add_sum_erase univ
      (fun j => if j = i then 0 else
        |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true))
      (mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp [hji]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold imbalance
  rw [Finset.sum_mul]
  rw [← Finset.add_sum_erase univ
    (fun i => if j = i then 0 else
      |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true))
    (mem_univ j)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≠ j := (mem_erase.mp hi).1
  have hji : j ≠ i := Ne.symm hij
  simp only [hji, ↓reduceIte]
  congr 1
  rw [collapsed_symm hxsym i j]
  have hsymSum : (∑ a : Bool, x (i, a) (j, false)) = ∑ b : Bool, x (j, false) (i, b) :=
    Finset.sum_congr rfl fun a _ => hxsym (i, a) (j, false)
  rw [hsymSum]

/-- General weighted objective limit for symmetric, zero-diagonal, nonnegative tables `x`. -/
theorem objective_meanDist_collapsed_le_weighted
    {c x : V × Bool → V × Bool → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hxsym : ∀ u v, x u v = x v u)
    (hxdiag : ∀ u, x u u = 0)
    (hxnonneg : ∀ u v, 0 ≤ x u v) :
    objective (meanDist c) (collapsed x) +
      (∑ i : V, x (i, false) (i, true) * c (i, false) (i, true)) ≤
      objective c x + ∑ i : V, imbalance x i * c (i, false) (i, true) := by
  rw [objective_meanDist_collapsed, objective_split hcsym hxsym hxdiag]
  have hsum :
      (∑ i : V, ∑ j ∈ univ.erase i, meanDist c i j * collapsed x i j) ≤
        (∑ i : V, ∑ j ∈ univ.erase i,
          ∑ a : Bool, ∑ b : Bool, c (i, a) (j, b) * x (i, a) (j, b)) +
        (∑ i : V, ∑ j ∈ univ.erase i,
          |(∑ b : Bool, x (i, false) (j, b)) - collapsed x i j / 2| * c (i, false) (i, true)) +
        (∑ i : V, ∑ j ∈ univ.erase i,
          |(∑ a : Bool, x (i, a) (j, false)) - collapsed x i j / 2| * c (j, false) (j, true)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    exact pair_coupling_bound hcsym hctri hxnonneg hij
  have hrowSum :
      (∑ i : V, ∑ j ∈ univ.erase i,
          |(∑ b : Bool, x (i, false) (j, b)) - collapsed x i j / 2| * c (i, false) (i, true)) =
        ∑ i : V, imbalance x i * c (i, false) (i, true) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold imbalance
    rw [Finset.sum_mul]
  rw [hrowSum, sum_col_imbalance_eq hxsym] at hsum
  linarith

/-- Unit-rung objective limit with pair imbalance terms on the right side. -/
theorem objective_meanDist_collapsed_le_unbalanced
    {c x : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (hpair : ∀ i, x (i, false) (i, true) = 1) :
    objective (meanDist c) (collapsed x) + (∑ i : V, c (i, false) (i, true)) ≤
      objective c x + ∑ i : V, imbalance x i * c (i, false) (i, true) := by
  simpa [hpair] using
    objective_meanDist_collapsed_le_weighted hsym htri hx.symm hx.diag_zero hx.nonneg

/-- For a symmetric zero-diagonal metric and unit rungs, the collapsed objective is equal
to or less than the initial objective. -/
theorem objective_meanDist_collapsed_le_objective
    {c x : V × Bool → V × Bool → ℝ}
    (hsym : ∀ u v, c u v = c v u)
    (hdiag : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hx : SubtourFeasible x)
    (hpair : ∀ i, x (i, false) (i, true) = 1) :
    objective (meanDist c) (collapsed x) ≤ objective c x := by
  have hunb := objective_meanDist_collapsed_le_unbalanced hsym htri hx hpair
  have hpen : ∑ i : V, imbalance x i * c (i, false) (i, true) ≤
      ∑ i : V, c (i, false) (i, true) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hc : 0 ≤ c (i, false) (i, true) := cost_nonneg hsym hdiag htri (i, false) (i, true)
    have himb : imbalance x i ≤ 1 := imbalance_le_one hx hpair i
    nlinarith
  linarith

end TransportBound

section Contraction

/-- Each quotient tour on `V` gives a tour at each root of `V × Bool` with a
weighted-credit cost limit for `y`. -/
theorem exists_tour_surplus_of_contracted
    {c x : V × Bool → V × Bool → ℝ} {y : V → V → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w)
    (hxsym : ∀ u v, x u v = x v u)
    (hxdiag : ∀ u, x u u = 0)
    (hxnonneg : ∀ u v, 0 ≤ x u v)
    (hyobj : objective (meanDist c) y ≤ objective (meanDist c) (collapsed x))
    (r : V) (l : List V) (ht : IsTour r l) (root : V × Bool) :
    ∃ t : List (V × Bool), IsTour root t ∧
      pathCost c root t root ≤
        (4 / 3 : ℝ) * objective c x +
          (pathCost (meanDist c) r l r - (4 / 3 : ℝ) * objective (meanDist c) y) +
          (1 / 3 : ℝ) *
            (3 * c (r, false) (r, true) -
              ∑ i : V,
                (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) *
                  c (i, false) (i, true)) := by
  obtain ⟨s, t₀, ht₀, hcost₀⟩ :=
    exists_tour_of_quotient_tour c hcsym hzero hctri (meanDist c) (fun _ _ => rfl) r l ht
  obtain ⟨t, ht_root, hrot⟩ := SelectedCutTours.reanchor root s ht₀
  have hobj := objective_meanDist_collapsed_le_weighted hcsym hctri hxsym hxdiag hxnonneg
  have hcredit_eq :
      (∑ i : V, (4 * x (i, false) (i, true) - 3 - 4 * imbalance x i) * c (i, false) (i, true)) =
        4 * (∑ i : V, x (i, false) (i, true) * c (i, false) (i, true)) -
          3 * (∑ i : V, c (i, false) (i, true)) -
          4 * (∑ i : V, imbalance x i * c (i, false) (i, true)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  refine ⟨t, ht_root, ?_⟩
  rw [hrot c]
  linarith

end Contraction

#print axioms meanDist_symm
#print axioms meanDist_nonneg
#print axioms meanDist_diag
#print axioms meanDist_triangle
#print axioms imbalance_nonneg
#print axioms imbalance_eq_zero_of_balanced
#print axioms imbalance_le_two_sub_rung
#print axioms imbalance_le_one
#print axioms pair_coupling_bound
#print axioms objective_meanDist_collapsed_le_weighted
#print axioms objective_meanDist_collapsed_le_unbalanced
#print axioms objective_meanDist_collapsed_le_objective
#print axioms exists_tour_surplus_of_contracted

end PairMeanCost
