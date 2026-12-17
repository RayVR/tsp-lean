import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

open Finset Set

namespace HalfCuts

theorem positive_alternative {I E : Type} [Fintype I] [Fintype E]
    (A : I → E → ℝ)
    (h : ∀ z : E → ℝ, (∀ e, 0 ≤ z e) →
      (∀ i, ∑ e, A i e * z e ≤ 0) → ∀ e, z e = 0) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ e, 0 < ∑ i, y i * A i e := by
  classical
  let column : E → I → ℝ := fun e i => A i e
  let negative : Set (I → ℝ) := {v | ∀ i, v i ≤ 0}
  let hull : Set (I → ℝ) := convexHull ℝ (Set.range column)
  have hnegative_convex : Convex ℝ negative := by
    intro x hx y hy a b ha hb hab i
    dsimp [negative] at hx hy ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  have hnegative_closed : IsClosed negative := by
    change IsClosed {v : I → ℝ | ∀ i, v i ≤ 0}
    have heq : {v : I → ℝ | ∀ i, v i ≤ 0} = ⋂ i, {v | v i ≤ 0} := by
      ext v
      simp
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_apply i : Continuous fun v : I → ℝ => v i) continuous_const
  have hhull_convex : Convex ℝ hull := by
    exact convex_convexHull ℝ (Set.range column)
  have hhull_compact : IsCompact hull := by
    exact (Set.finite_range column).isCompact_convexHull
  have hdisjoint : Disjoint negative hull := by
    rw [Set.disjoint_left]
    intro p hp hpHull
    obtain ⟨J, instJ, w, z, hw, hsum, hz, hpz⟩ :=
      mem_convexHull_iff_exists_fintype.mp hpHull
    letI : Fintype J := instJ
    choose e he using hz
    let q : E → ℝ := fun a => ∑ j, if e j = a then w j else 0
    have hq_nonneg : ∀ a, 0 ≤ q a := by
      intro a
      exact Finset.sum_nonneg fun j hj => by
        split
        · exact hw j
        · exact le_rfl
    have hsumq : ∑ a, q a = 1 := by
      calc
        ∑ a, q a = ∑ j, ∑ a, if e j = a then w j else 0 := by
          simp only [q]
          rw [Finset.sum_comm]
        _ = ∑ j, w j := by
          apply Finset.sum_congr rfl
          intro j hj
          simp
        _ = 1 := hsum
    have hrow : ∀ i, ∑ a, A i a * q a ≤ 0 := by
      intro i
      have hpzi := congrFun hpz i
      have heval : (∑ j, w j * z j i) = p i := by
        simpa [smul_eq_mul] using hpzi
      calc
        ∑ a, A i a * q a = ∑ j, w j * A i (e j) := by
          simp only [q, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          simp [mul_comm]
        _ = ∑ j, w j * z j i := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← he j]
        _ = p i := heval
        _ ≤ 0 := hp i
    have hzero := h q hq_nonneg hrow
    have : (∑ a, q a) = 0 := Finset.sum_eq_zero fun a ha => hzero a
    linarith
  obtain ⟨f, u, v, hneg, huv, hcol⟩ :=
    geometric_hahn_banach_closed_compact hnegative_convex hnegative_closed
      hhull_convex hhull_compact hdisjoint
  let basis (i : I) : I → ℝ := Pi.single i 1
  let y : I → ℝ := fun i => f (basis i)
  have hzero_mem : (0 : I → ℝ) ∈ negative := by
    intro i
    simp
  have hu : 0 < u := by
    simpa using hneg 0 hzero_mem
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    by_contra hi
    have hyneg : y i < 0 := lt_of_not_ge hi
    let t : ℝ := (u + 1) / (-y i)
    have ht : 0 ≤ t := by
      dsimp [t]
      exact div_nonneg (by linarith) (by linarith)
    have hmem : (-t) • basis i ∈ negative := by
      intro j
      dsimp [negative, basis]
      by_cases hji : j = i
      · subst j
        simp [ht]
      · simp [Pi.single_apply, hji]
    have hlt := hneg ((-t) • basis i) hmem
    have hmap : f ((-t) • basis i) = u + 1 := by
      rw [f.map_smul]
      change (-t) * y i = u + 1
      dsimp [t]
      have hypos : 0 < -y i := neg_pos.mpr hyneg
      field_simp [ne_of_gt hypos]
      ring
    rw [hmap] at hlt
    linarith
  refine ⟨y, hy, ?_⟩
  intro e
  have hcolumn_mem : column e ∈ hull := by
    exact (subset_convexHull ℝ (Set.range column)) (Set.mem_range_self e)
  have hpositive : 0 < f (column e) := by
    have := hcol (column e) hcolumn_mem
    linarith
  have hcolumn : column e = ∑ i, A i e • basis i := by
    funext j
    dsimp [column]
    symm
    rw [Finset.sum_apply]
    calc
      ∑ i, (A i e • basis i) j = (A j e • basis j) j := by
        apply Fintype.sum_eq_single j
        intro i hij
        simp [basis, Pi.single_apply, hij]
      _ = A j e := by simp [basis]
  rw [hcolumn, map_sum] at hpositive
  simpa [y, basis, mul_comm] using hpositive

end HalfCuts

#print axioms HalfCuts.positive_alternative
