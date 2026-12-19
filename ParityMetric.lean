import BridgeExchange
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Shortest distances from binary chains

An edge subset joins two cities if its only odd vertices are the two ends.
The symmetric difference of two subsets proves the triangle inequality.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]

private def HasBoundary (g : E → V × V) (P : E → ZMod 2) (u v : V) : Prop :=
  ∀ f : V → ZMod 2,
    (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v

private def vectorCost (w : E → ℝ) (P : E → ZMod 2) : ℝ :=
  ∑ e, (P e).val * w e

theorem zmod_two_double : ∀ x : ZMod 2, x + x = 0 := by decide

omit [DecidableEq E] in
private theorem boundary_zero (g : E → V × V) (u : V) :
    HasBoundary g 0 u u := by
  intro f
  simp only [Pi.zero_apply, zero_mul, sum_const_zero]
  exact (zmod_two_double (f u)).symm

private theorem boundary_edge (g : E → V × V) (e : E) :
    HasBoundary g (fun p ↦ if p = e then 1 else 0) (g e).1 (g e).2 := by
  intro f
  simp

omit [DecidableEq E] in
private theorem boundary_add {g : E → V × V} {P Q : E → ZMod 2} {u v z : V}
    (hP : HasBoundary g P u v) (hQ : HasBoundary g Q v z) :
    HasBoundary g (P + Q) u z := by
  intro f
  simp only [Pi.add_apply, add_mul, sum_add_distrib, hP f, hQ f]
  calc
    f u + f v + (f v + f z) = f u + (f v + f v) + f z := by ac_rfl
    _ = f u + f z := by rw [zmod_two_double, add_zero]

omit [DecidableEq E] in
private theorem vectorCost_add_le (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (P Q : E → ZMod 2) :
    vectorCost w (P + Q) ≤ vectorCost w P + vectorCost w Q := by
  unfold vectorCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ZMod.val_add_le (P e) (Q e)) (hw e)

theorem boundary_exists (g : E → V × V) (u v : V)
    (h : ∀ f : V → Bool, (∀ e, f (g e).1 = f (g e).2) → f u = f v) :
    ∃ P : E → ZMod 2, ∀ f : V → ZMod 2,
      (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v := by
  classical
  let reachable : V → Bool := fun z ↦ decide (∃ P, HasBoundary g P u z)
  have hedge (e : E) : reachable (g e).1 = reachable (g e).2 := by
    rw [Bool.eq_iff_iff]
    simp only [reachable, decide_eq_true_eq]
    constructor
    · rintro ⟨P, hP⟩
      exact ⟨P + (fun p ↦ if p = e then 1 else 0), boundary_add hP (boundary_edge g e)⟩
    · rintro ⟨P, hP⟩
      exact ⟨P + (fun p ↦ if p = e then 1 else 0),
        boundary_add hP (by
          intro f
          simpa only [add_comm] using boundary_edge g e f)⟩
  have huv : reachable u = reachable v := h reachable hedge
  have hu : reachable u = true := by
    simp only [reachable, decide_eq_true_eq]
    exact ⟨0, boundary_zero g u⟩
  have hv : reachable v = true := huv.symm.trans hu
  exact of_decide_eq_true hv

theorem parity_metric {V E : Type} [Fintype E] [DecidableEq E]
    (g : E → V × V) (h : Connected g univ) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ c : V → V → ℝ,
      (∀ u v, c u v = c v u) ∧
      (∀ u, c u u = 0) ∧
      (∀ u v, 0 ≤ c u v) ∧
      (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ e, c (g e).1 (g e).2 ≤ w e) ∧
      ∀ u v, ∃ P : E → ZMod 2,
        (∀ f : V → ZMod 2,
          (∑ e, P e * (f (g e).1 + f (g e).2)) = f u + f v) ∧
        (∑ e, (P e).val * w e) = c u v := by
  classical
  have hmin (u v : V) : ∃ P, HasBoundary g P u v ∧
      ∀ Q, HasBoundary g Q u v → vectorCost w P ≤ vectorCost w Q := by
    let A := univ.filter fun P ↦ HasBoundary g P u v
    obtain ⟨P, hP⟩ := boundary_exists g u v (fun f hf ↦ h f (fun e _ ↦ hf e) u v)
    obtain ⟨Q, hQ, hQmin⟩ := exists_min_image A (vectorCost w)
      ⟨P, mem_filter.mpr ⟨mem_univ _, hP⟩⟩
    exact ⟨Q, (mem_filter.mp hQ).2,
      fun R hR ↦ hQmin R (mem_filter.mpr ⟨mem_univ _, hR⟩)⟩
  choose P hP hPmin using hmin
  let c := fun u v ↦ vectorCost w (P u v)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    apply le_antisymm
    · exact hPmin u v _ (by simpa [HasBoundary, add_comm] using hP v u)
    · exact hPmin v u _ (by simpa [HasBoundary, add_comm] using hP u v)
  · intro u
    apply le_antisymm
    · simpa [c, vectorCost] using hPmin u u 0 (boundary_zero g u)
    · exact sum_nonneg fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw e)
  · intro u v
    exact sum_nonneg fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw e)
  · intro u v z
    exact (hPmin u z _ (boundary_add (hP u v) (hP v z))).trans
      (vectorCost_add_le w hw _ _)
  · intro e
    have hm := hPmin (g e).1 (g e).2 _ (boundary_edge g e)
    have hedge : vectorCost w (fun p ↦ if p = e then 1 else 0) = w e := by
      unfold vectorCost
      rw [Fintype.sum_eq_single e]
      · norm_num [ZMod.val_one]
      · intro p hp
        simp [hp]
    exact hm.trans_eq hedge
  · intro u v
    exact ⟨P u v, hP u v, rfl⟩

#print axioms parity_metric

end
end RailBridge
