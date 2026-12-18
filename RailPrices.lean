import RailRoutes
import PathSubtour
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Metrics from rail prices

Select a bit vector of minimum price with the specified boundary.
Addition of bit vectors gives the triangle inequality.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def uses (P : Steps I n) (i : I) : ℕ := ∑ t, (P i t).val

def lengthOf (P : Steps I n) : ℕ := ∑ i, uses P i

def price (w : I → ℝ) (P : Steps I n) : ℝ := ∑ i, w i * (uses P i : ℝ)

omit [Fintype I] [DecidableEq I] in
theorem uses_le (P : Steps I n) (i : I) : uses P i ≤ n := by
  have h (t) : (P i t).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  simpa [uses] using sum_le_sum (s := univ) (fun j _ => h j)

omit [DecidableEq I] in
theorem price_add (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (P Q : Steps I n) :
    price w (P + Q) ≤ price w P + price w Q := by
  unfold price
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add, ← Nat.cast_add]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (hw i)
  unfold uses
  rw [← sum_add_distrib]
  exact sum_le_sum fun t _ => ZMod.val_add_le (P i t) (Q i t)

theorem price_step (w : I → ℝ) (i : I) (s : Fin n) : price w (oneStep i s) = w i := by
  unfold price
  rw [Fintype.sum_eq_single i]
  · have h : uses (oneStep i s) i = 1 := by
      simp [uses, oneStep, apply_ite ZMod.val]
      decide
    rw [h, Nat.cast_one, mul_one]
  · intro j hj
    simp [uses, oneStep, hj]

variable (R : Equiv.Perm (I × Bool))
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)

include h4

theorem route_exists (x y : City I n) : ∃ P, Route R x y P := by
  classical
  have along (i : I) (t : Fin (n + 1)) : ∃ P, Route R (i, 0) (i, t) P := by
    induction t using Fin.induction with
    | zero => exact ⟨0, route_refl R _⟩
    | succ s ih =>
      obtain ⟨P, hp⟩ := ih
      exact ⟨_, hp.add (route_step R i s)⟩
  let g := fun i => decide (∃ P, Route R x (i, 0) P)
  have atCap (p : I × Bool) : g p.1 = true ↔ ∃ P, Route R x (tip n p) P := by
    obtain ⟨P, hp⟩ := along p.1 (tip n p).2
    dsimp [g]
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h.add hp⟩, fun ⟨_, h⟩ => ⟨_, h.add hp.symm⟩⟩
  have hg (p) : g p.1 = g (R p).1 := by
    rw [Bool.eq_iff_iff, atCap, atCap]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h.add (route_cap R p)⟩,
      fun ⟨_, h⟩ => ⟨_, h.add (route_cap R p).symm⟩⟩
  have he : g x.1 = g y.1 := by
    by_contra h
    have hx := h4 g ⟨_, _, h⟩
    rw [filter_eq_empty_iff.mpr (fun p _ hp => hp (hg p)), card_empty] at hx
    omega
  obtain ⟨_, hx⟩ := along x.1 x.2
  obtain ⟨_, hy⟩ := along y.1 y.2
  have hx' : g x.1 = true := decide_eq_true ⟨_, hx.symm⟩
  obtain ⟨_, hp⟩ : ∃ P, Route R x (y.1, 0) P := of_decide_eq_true (he ▸ hx' : g y.1 = true)
  exact ⟨_, hp.add hy⟩

theorem route_metric (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (P : City I n → City I n → Steps I n) (c : City I n → City I n → ℝ),
      (∀ x y, Route R x y (P x y)) ∧
      (∀ x y, c x y = price w (P x y)) ∧
      (∀ x y, c x y = c y x) ∧ (∀ x, c x x = 0) ∧
      (∀ x y z, c x z ≤ c x y + c y z) ∧
      (∀ p, c (tip n p) (tip n (R p)) = 0) ∧
      ∀ i (s : Fin n), c (i, s.castSucc) (i, s.succ) ≤ w i := by
  classical
  have hmin (x y : City I n) : ∃ P, Route R x y P ∧ ∀ Q, Route R x y Q → price w P ≤ price w Q := by
    let A := univ.filter fun P => Route R x y P
    obtain ⟨P, hp⟩ := route_exists R h4 x y
    obtain ⟨Q, hQ, hm⟩ := exists_min_image A (price w) ⟨P, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    exact ⟨Q, (mem_filter.mp hQ).2, fun S hS => hm S (mem_filter.mpr ⟨mem_univ _, hS⟩)⟩
  choose P hp hm using hmin
  have hz (x y) (h : Route R x y (0 : Steps I n)) : price w (P x y) = 0 := by
    apply le_antisymm
    · simpa [price, uses] using hm x y _ h
    · exact sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  refine ⟨P, fun x y => price w (P x y), hp, fun _ _ => rfl, ?_, fun x => hz x x (route_refl R _),
    ?_, fun p => hz _ _ (route_cap R p), ?_⟩
  · exact fun x y => le_antisymm (hm _ _ _ (hp y x).symm) (hm _ _ _ (hp x y).symm)
  · exact fun x y z => (hm _ _ _ ((hp x y).add (hp y z))).trans (price_add w hw _ _)
  · intro i s
    exact (hm _ _ _ (route_step R i s)).trans_eq (price_step w i s)

#print axioms route_metric

end
end RailBridge.Subdivision
