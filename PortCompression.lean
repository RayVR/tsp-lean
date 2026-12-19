import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Port compression for external weights

Each vertex has a port `(i, a)` in `I × Bool`.
External weights between vertices add to a symmetric weight `portWeight` on pairs of ports.
If each port has total external weight `1`, the minimum adjusted cost gives a symmetric cost `D` on ports.
The port objective plus the sum of block floors is not more than the external edge cost plus the external vertex cost.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

variable {I V : Type*} [DecidableEq I]

/-- Give the edge weight between vertices in different blocks, and zero in the same block. -/
def externalWeight (port : V → I × Bool) (x : V → V → ℝ) (u v : V) : ℝ :=
  if (port u).1 = (port v).1 then 0 else x u v

/-- Give the total external weight at a vertex. -/
def externalMass [Fintype V] (port : V → I × Bool) (x : V → V → ℝ) (u : V) : ℝ :=
  ∑ v : V, externalWeight port x u v

/-- Give the sum of external weights from port `p` to port `q`. -/
def portWeight [Fintype V] (port : V → I × Bool) (x : V → V → ℝ) (p q : I × Bool) : ℝ :=
  if p.1 = q.1 then 0 else
    ∑ u ∈ univ.filter (fun u => port u = p),
      ∑ v ∈ univ.filter (fun v => port v = q), x u v

/-- Give the floor value of a port: `m p.1` for `true` and zero for `false`. -/
def portFloor (m : I → ℝ) (p : I × Bool) : ℝ :=
  if p.2 then m p.1 else 0

private lemma externalWeight_symm (port : V → I × Bool) {x : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u) (u v : V) :
    externalWeight port x u v = externalWeight port x v u := by
  unfold externalWeight
  by_cases h : (port u).1 = (port v).1
  · simp [h]
  · simp [h, Ne.symm h, hx u v]

section Aggregation

variable [Fintype V]

private lemma portWeight_eq_sum_externalWeight (port : V → I × Bool) (x : V → V → ℝ)
    (p q : I × Bool) :
    portWeight port x p q =
      ∑ u ∈ univ.filter (fun u => port u = p),
        ∑ v ∈ univ.filter (fun v => port v = q), externalWeight port x u v := by
  unfold portWeight externalWeight
  by_cases h : p.1 = q.1
  · rw [if_pos h]
    symm
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, if_pos h]
  · rw [if_neg h]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, if_neg h]

/-- Show that `portWeight` is zero if two ports are in the same block. -/
theorem portWeight_same_block (port : V → I × Bool) (x : V → V → ℝ)
    {p q : I × Bool} (h : p.1 = q.1) :
    portWeight port x p q = 0 := by
  simp [portWeight, h]

/-- Show that `portWeight` is nonnegative if `x` is nonnegative. -/
theorem portWeight_nonneg (port : V → I × Bool) {x : V → V → ℝ}
    (hx : ∀ u v, 0 ≤ x u v) (p q : I × Bool) :
    0 ≤ portWeight port x p q := by
  unfold portWeight
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun u _ => sum_nonneg fun v _ => hx u v

/-- Show that `portWeight` is symmetric if `x` is symmetric. -/
theorem portWeight_symm (port : V → I × Bool) {x : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u) (p q : I × Bool) :
    portWeight port x p q = portWeight port x q p := by
  unfold portWeight
  by_cases h : p.1 = q.1
  · simp [h]
  · simp only [h, Ne.symm h, ↓reduceIte]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => hx u v

end Aggregation

section Compression

variable [Fintype I] [Fintype V]

/-- Show that the row sum of `portWeight` at `p` is equal to the total external mass at `p`. -/
theorem portWeight_sum_right (port : V → I × Bool) (x : V → V → ℝ) (p : I × Bool) :
    ∑ q : I × Bool, portWeight port x p q =
      ∑ u ∈ univ.filter (fun u => port u = p), externalMass port x u := by
  simp_rw [portWeight_eq_sum_externalWeight]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simpa [externalMass] using
    sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := (univ : Finset (I × Bool)))
      (g := port) (fun _ _ => mem_univ _) (fun v => externalWeight port x u v)

/-- Show that the column sum of `portWeight` at `q` is equal to the total external mass at `q`. -/
theorem portWeight_sum_left (port : V → I × Bool) {x : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u) (q : I × Bool) :
    ∑ p : I × Bool, portWeight port x p q =
      ∑ v ∈ univ.filter (fun v => port v = q), externalMass port x v := by
  simp_rw [portWeight_symm port hx _ q]
  exact portWeight_sum_right port x q

/-- Show that a `portWeight` sum on ports is equal to an `externalWeight` sum on vertices. -/
theorem sum_portWeight_mul (port : V → I × Bool) (x : V → V → ℝ)
    (f : (I × Bool) → (I × Bool) → ℝ) :
    (∑ p : I × Bool, ∑ q : I × Bool, portWeight port x p q * f p q) =
      ∑ u : V, ∑ v : V, externalWeight port x u v * f (port u) (port v) := by
  have hinner (p : I × Bool) :
      (∑ q : I × Bool, portWeight port x p q * f p q) =
        ∑ u ∈ univ.filter (fun u => port u = p),
          ∑ v : V, externalWeight port x u v * f (port u) (port v) := by
    have hq (q : I × Bool) :
        portWeight port x p q * f p q =
          ∑ u ∈ univ.filter (fun u => port u = p),
            ∑ v ∈ univ.filter (fun v => port v = q),
              externalWeight port x u v * f (port u) (port v) := by
      rw [portWeight_eq_sum_externalWeight, sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_mul]
      refine sum_congr rfl fun v hv => ?_
      rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]
    simp_rw [hq]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    exact sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := (univ : Finset (I × Bool)))
      (g := port) (fun _ _ => mem_univ _) (fun v => externalWeight port x u v * f (port u) (port v))
  simp_rw [hinner]
  exact sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := (univ : Finset (I × Bool)))
    (g := port) (fun _ _ => mem_univ _)
    (fun u => ∑ v : V, externalWeight port x u v * f (port u) (port v))

omit [DecidableEq I] in
private lemma sum_portFloor (m : I → ℝ) :
    ∑ p : I × Bool, portFloor m p = ∑ i : I, m i := by
  rw [Fintype.sum_prod_type]
  simp [portFloor]

/-- Give a symmetric nonnegative cost `D` on ports from external edge costs.
Each port pair with positive `portWeight` has a vertex pair that gives `D`.
The port objective plus the sum of block floors is not more than the external edge cost plus the external vertex cost. -/
theorem port_compression (port : V → I × Bool) {x : V → V → ℝ}
    (hx_symm : ∀ u v, x u v = x v u) (hx_nonneg : ∀ u v, 0 ≤ x u v)
    (hunit : ∀ p : I × Bool,
      ∑ u ∈ univ.filter (fun u => port u = p), externalMass port x u = 1)
    {c : V → V → ℝ} (hc_symm : ∀ u v, c u v = c v u) (hc_nonneg : ∀ u v, 0 ≤ c u v)
    (m : I → ℝ) (d : V → ℝ)
    (hd : ∀ u v, (port u).1 ≠ (port v).1 → 0 < x u v → portFloor m (port u) ≤ d u) :
    ∃ D : (I × Bool) → (I × Bool) → ℝ,
      (∀ p q, D p q = D q p) ∧
      (∀ p q, 0 ≤ D p q) ∧
      (∀ p q, p.1 = q.1 → D p q = 0) ∧
      (∀ p q, 0 < portWeight port x p q →
        ∃ u v, port u = p ∧ port v = q ∧ 0 < x u v ∧
          D p q = c u v + d u + d v - portFloor m p - portFloor m q) ∧
      (∑ p : I × Bool, ∑ q : I × Bool, portWeight port x p q * D p q / 2) + ∑ i : I, m i ≤
        (∑ u : V, ∑ v : V, externalWeight port x u v * c u v / 2) +
          ∑ u : V, externalMass port x u * d u := by
  classical
  let red : V × V → ℝ := fun uv =>
    c uv.1 uv.2 + d uv.1 + d uv.2 - portFloor m (port uv.1) - portFloor m (port uv.2)
  let supp : (I × Bool) → (I × Bool) → Finset (V × V) := fun p q =>
    univ.filter fun uv : V × V => port uv.1 = p ∧ port uv.2 = q ∧ 0 < x uv.1 uv.2
  let D : (I × Bool) → (I × Bool) → ℝ := fun p q =>
    if h : p.1 ≠ q.1 ∧ (supp p q).Nonempty then
      ((supp p q).image red).min' (h.2.image red)
    else 0
  have hred_symm (u v : V) : red (u, v) = red (v, u) := by
    dsimp only [red]
    rw [hc_symm u v]
    ring
  have himage_symm (p q : I × Bool) : (supp p q).image red = (supp q p).image red := by
    ext r
    simp only [mem_image, mem_filter, mem_univ, true_and, supp, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, hv, hpos⟩, rfl⟩
      exact ⟨v, u, ⟨hv, hu, by rwa [hx_symm v u]⟩, (hred_symm u v).symm⟩
    · rintro ⟨v, u, ⟨hv, hu, hpos⟩, rfl⟩
      exact ⟨u, v, ⟨hu, hv, by rwa [hx_symm u v]⟩, hred_symm u v⟩
  have hsupp_ne_symm (p q : I × Bool) : (supp p q).Nonempty ↔ (supp q p).Nonempty := by
    constructor
    · rintro ⟨⟨u, v⟩, huv⟩
      simp only [mem_filter, mem_univ, true_and, supp] at huv
      refine ⟨(v, u), ?_⟩
      simp only [mem_filter, mem_univ, true_and, supp]
      exact ⟨huv.2.1, huv.1, by rw [hx_symm v u]; exact huv.2.2⟩
    · rintro ⟨⟨v, u⟩, hvu⟩
      simp only [mem_filter, mem_univ, true_and, supp] at hvu
      refine ⟨(u, v), ?_⟩
      simp only [mem_filter, mem_univ, true_and, supp]
      exact ⟨hvu.2.1, hvu.1, by rw [hx_symm u v]; exact hvu.2.2⟩
  have hD_symm (p q : I × Bool) : D p q = D q p := by
    dsimp only [D]
    by_cases h : p.1 ≠ q.1 ∧ (supp p q).Nonempty
    · have h' : q.1 ≠ p.1 ∧ (supp q p).Nonempty := ⟨Ne.symm h.1, (hsupp_ne_symm p q).mp h.2⟩
      rw [dif_pos h, dif_pos h']
      congr 1
      exact himage_symm p q
    · have h' : ¬ (q.1 ≠ p.1 ∧ (supp q p).Nonempty) := by
        rintro ⟨hne, hneS⟩
        exact h ⟨Ne.symm hne, (hsupp_ne_symm p q).mpr hneS⟩
      rw [dif_neg h, dif_neg h']
  have hD_nonneg (p q : I × Bool) : 0 ≤ D p q := by
    dsimp only [D]
    split_ifs with h
    · obtain ⟨⟨u, v⟩, huv, hval⟩ := mem_image.mp (min'_mem _ (h.2.image red))
      simp only [mem_filter, mem_univ, true_and, supp] at huv
      have hne_uv : (port u).1 ≠ (port v).1 := by
        rw [huv.1, huv.2.1]
        exact h.1
      have hdu : portFloor m (port u) ≤ d u := hd u v hne_uv huv.2.2
      have hdv : portFloor m (port v) ≤ d v :=
        hd v u (Ne.symm hne_uv) (by rw [hx_symm v u]; exact huv.2.2)
      have hc0 : 0 ≤ c u v := hc_nonneg u v
      rw [← hval]
      dsimp only [red]
      linarith
    · exact le_rfl
  have hD_same (p q : I × Bool) (h : p.1 = q.1) : D p q = 0 := by
    dsimp only [D]
    rw [dif_neg]
    intro hc
    exact hc.1 h
  have hD_witness (p q : I × Bool) (hb : 0 < portWeight port x p q) :
      ∃ u v, port u = p ∧ port v = q ∧ 0 < x u v ∧
        D p q = c u v + d u + d v - portFloor m p - portFloor m q := by
    have hne : p.1 ≠ q.1 := by
      intro h
      rw [portWeight_same_block port x h] at hb
      exact lt_irrefl 0 hb
    have hsupp : (supp p q).Nonempty := by
      refine Classical.byContradiction fun hempty => ?_
      have hzero : portWeight port x p q = 0 := by
        unfold portWeight
        rw [if_neg hne]
        refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
        have hnotpos : ¬ 0 < x u v := by
          intro hpos
          exact hempty ⟨(u, v), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2,
            (mem_filter.mp hv).2, hpos⟩⟩
        exact le_antisymm (not_lt.mp hnotpos) (hx_nonneg u v)
      linarith
    have hcond : p.1 ≠ q.1 ∧ (supp p q).Nonempty := ⟨hne, hsupp⟩
    obtain ⟨⟨u, v⟩, huv, hval⟩ := mem_image.mp (min'_mem _ (hsupp.image red))
    simp only [mem_filter, mem_univ, true_and, supp] at huv
    refine ⟨u, v, huv.1, huv.2.1, huv.2.2, ?_⟩
    dsimp only [D]
    rw [dif_pos hcond, ← hval]
    dsimp only [red]
    rw [huv.1, huv.2.1]
  have hpoint (u v : V) :
      externalWeight port x u v * D (port u) (port v) ≤
        externalWeight port x u v * red (u, v) := by
    unfold externalWeight
    by_cases hblk : (port u).1 = (port v).1
    · simp [hblk]
    · rw [if_neg hblk]
      rcases eq_or_lt_of_le (hx_nonneg u v) with hx0 | hpos
      · simp [← hx0]
      · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
        have hmem : (u, v) ∈ supp (port u) (port v) :=
          mem_filter.mpr ⟨mem_univ _, rfl, rfl, hpos⟩
        have hcond : (port u).1 ≠ (port v).1 ∧ (supp (port u) (port v)).Nonempty :=
          ⟨hblk, ⟨(u, v), hmem⟩⟩
        dsimp only [D]
        rw [dif_pos hcond]
        exact min'_le _ _ (mem_image_of_mem red hmem)
  have hsum_le :
      (∑ p : I × Bool, ∑ q : I × Bool, portWeight port x p q * D p q) ≤
        ∑ u : V, ∑ v : V, externalWeight port x u v * red (u, v) := by
    rw [sum_portWeight_mul]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => hpoint u v
  have hred_expand :
      (∑ u : V, ∑ v : V, externalWeight port x u v * red (u, v)) =
        (∑ u : V, ∑ v : V, externalWeight port x u v * c u v) +
        (∑ u : V, ∑ v : V, externalWeight port x u v * d u) +
        (∑ u : V, ∑ v : V, externalWeight port x u v * d v) -
        (∑ u : V, ∑ v : V, externalWeight port x u v * portFloor m (port u)) -
        (∑ u : V, ∑ v : V, externalWeight port x u v * portFloor m (port v)) := by
    have hpt (u v : V) :
        externalWeight port x u v * red (u, v) =
          externalWeight port x u v * c u v +
          externalWeight port x u v * d u +
          externalWeight port x u v * d v -
          externalWeight port x u v * portFloor m (port u) -
          externalWeight port x u v * portFloor m (port v) := by
      dsimp only [red]
      ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib]
  have hd_left :
      (∑ u : V, ∑ v : V, externalWeight port x u v * d u) =
        ∑ u : V, externalMass port x u * d u := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, externalMass]
  have hd_right :
      (∑ u : V, ∑ v : V, externalWeight port x u v * d v) =
        ∑ v : V, externalMass port x v * d v := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp_rw [externalWeight_symm port hx_symm _ v]
    rw [← sum_mul, externalMass]
  have hfl_left :
      (∑ u : V, ∑ v : V, externalWeight port x u v * portFloor m (port u)) = ∑ i : I, m i := by
    rw [← sum_portWeight_mul port x (fun p _ => portFloor m p)]
    have hrow (p : I × Bool) :
        (∑ q : I × Bool, portWeight port x p q * portFloor m p) = portFloor m p := by
      rw [← sum_mul, portWeight_sum_right, hunit p, one_mul]
    simp_rw [hrow]
    exact sum_portFloor m
  have hfl_right :
      (∑ u : V, ∑ v : V, externalWeight port x u v * portFloor m (port v)) = ∑ i : I, m i := by
    rw [← sum_portWeight_mul port x (fun _ q => portFloor m q), sum_comm]
    have hcol (q : I × Bool) :
        (∑ p : I × Bool, portWeight port x p q * portFloor m q) = portFloor m q := by
      rw [← sum_mul, portWeight_sum_left port hx_symm, hunit q, one_mul]
    simp_rw [hcol]
    exact sum_portFloor m
  have hdiv_lhs :
      (∑ p : I × Bool, ∑ q : I × Bool, portWeight port x p q * D p q / 2) =
        (∑ p : I × Bool, ∑ q : I × Bool, portWeight port x p q * D p q) / 2 := by
    simp_rw [div_eq_mul_inv, ← sum_mul]
  have hdiv_rhs :
      (∑ u : V, ∑ v : V, externalWeight port x u v * c u v / 2) =
        (∑ u : V, ∑ v : V, externalWeight port x u v * c u v) / 2 := by
    simp_rw [div_eq_mul_inv, ← sum_mul]
  refine ⟨D, hD_symm, hD_nonneg, hD_same, hD_witness, ?_⟩
  rw [hdiv_lhs, hdiv_rhs]
  rw [hred_expand, hd_left, hd_right, hfl_left, hfl_right] at hsum_le
  linarith

end Compression

#print axioms portWeight_same_block
#print axioms portWeight_nonneg
#print axioms portWeight_symm
#print axioms portWeight_sum_right
#print axioms portWeight_sum_left
#print axioms sum_portWeight_mul
#print axioms port_compression

end

end TightChain
