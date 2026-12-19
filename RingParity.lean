import PrismBase
import ParityTour

/-!
# Metric tour bound on a ring of pairs

Each column has one rung, and each gap has one horizontal edge.
If the arrival and departure at column `b` are equal, a second rung at column `b` makes all vertex degrees even.
-/

namespace PrismBarrier

open Finset

noncomputable section

/-- A ring of pairs with at most one exception at column `b` has a metric tour.
The tour cost is at most the sum of the horizontal edges, all rungs, and one rung at `b`. -/
theorem ring_parity {n : ℕ} [NeZero n] (r : City n) (b : Fin n) (u v : Fin n → Bool)
    (hmatch : ∀ i : Fin n, i + 1 ≠ b → v i = u (i + 1))
    {c : City n → City n → ℝ} (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (∑ i : Fin n, c (i, u i) (i + 1, !(v i))) +
        (∑ i : Fin n, c (i, false) (i, true)) + c (b, false) (b, true) := by
  letI : Nontrivial (City n) := ⟨⟨(0, false), (0, true), by simp⟩⟩
  let extra : City n × City n :=
    if v (b - 1) = u b then ((b, false), (b, false)) else ((b, false), (b, true))
  let ends : Sum (Fin n) (Sum (Fin n) Unit) → City n × City n
    | .inl i => ((i, u i), (i + 1, !(v i)))
    | .inr (.inl i) => ((i, false), (i, true))
    | .inr (.inr ()) => extra
  have heven (f : City n → ZMod 2) :
      (∑ e : Sum (Fin n) (Sum (Fin n) Unit), (f (ends e).1 + f (ends e).2)) = 0 := by
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hpair (k : Fin n) (a d : Bool) :
        f (k, a) + f (k, !d) + (f (k, false) + f (k, true)) =
          if d = a then 0 else f (k, false) + f (k, true) := by
      cases a <;> cases d <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false]
      · exact h2 _
      · rw [h2, zero_add]
      · rw [h2, zero_add]
      · rw [add_comm (f (k, true)) (f (k, false)), h2]
    have hdep : (∑ i : Fin n, f (i, u i)) = ∑ i : Fin n, f (i + 1, u (i + 1)) :=
      (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => f (i, u i))).symm
    have hrung : (∑ i : Fin n, (f (i, false) + f (i, true))) =
        ∑ i : Fin n, (f (i + 1, false) + f (i + 1, true)) :=
      (Equiv.sum_comp (Equiv.addRight (1 : Fin n))
        (fun i => f (i, false) + f (i, true))).symm
    have hmain :
        (∑ i : Fin n, (f (i, u i) + f (i + 1, !(v i)))) +
            (∑ i : Fin n, (f (i, false) + f (i, true))) =
          if v (b - 1) = u b then 0 else f (b, false) + f (b, true) := by
      calc
        (∑ i : Fin n, (f (i, u i) + f (i + 1, !(v i)))) +
            (∑ i : Fin n, (f (i, false) + f (i, true))) =
            (∑ i : Fin n, f (i, u i)) + (∑ i : Fin n, f (i + 1, !(v i))) +
              (∑ i : Fin n, (f (i, false) + f (i, true))) := by
              rw [sum_add_distrib]
        _ = (∑ i : Fin n, f (i + 1, u (i + 1))) + (∑ i : Fin n, f (i + 1, !(v i))) +
              (∑ i : Fin n, (f (i + 1, false) + f (i + 1, true))) := by
              rw [hdep, hrung]
        _ = ∑ i : Fin n,
              (f (i + 1, u (i + 1)) + f (i + 1, !(v i)) +
                (f (i + 1, false) + f (i + 1, true))) := by
              rw [← sum_add_distrib, ← sum_add_distrib]
        _ = ∑ i : Fin n,
              (if v i = u (i + 1) then 0 else f (i + 1, false) + f (i + 1, true)) := by
              refine sum_congr rfl fun i _ => hpair (i + 1) (u (i + 1)) (v i)
        _ = if v (b - 1) = u (b - 1 + 1) then 0
              else f (b - 1 + 1, false) + f (b - 1 + 1, true) := by
              refine sum_eq_single (b - 1) ?_ (by simp)
              intro i _ hi
              have hne : i + 1 ≠ b := fun h => hi (eq_sub_of_add_eq h)
              simp [hmatch i hne]
        _ = if v (b - 1) = u b then 0 else f (b, false) + f (b, true) := by
              rw [sub_add_cancel]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, ends]
    rw [← add_assoc, hmain]
    by_cases h : v (b - 1) = u b
    · simp only [extra, h, ↓reduceIte, zero_add]
      exact h2 _
    · simp only [extra, h, ↓reduceIte]
      exact h2 _
  have hconn (f : City n → Bool)
      (hf : ∀ e : Sum (Fin n) (Sum (Fin n) Unit), f (ends e).1 = f (ends e).2) :
      ∀ x y : City n, f x = f y := by
    have hcol (i : Fin n) (s : Bool) : f (i, s) = f (i, false) := by
      cases s
      · rfl
      · exact (hf (.inr (.inl i))).symm
    have hstep (i : Fin n) : f (i, false) = f (i + 1, false) := by
      calc
        f (i, false) = f (i, u i) := (hcol i (u i)).symm
        _ = f (i + 1, !(v i)) := hf (.inl i)
        _ = f (i + 1, false) := hcol (i + 1) (!(v i))
    have hnat (k : ℕ) : f ((k : Fin n), false) = f (0, false) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        push_cast
        exact (hstep (k : Fin n)).symm.trans ih
    have hall (x : City n) : f x = f (0, false) := by
      rcases x with ⟨i, s⟩
      calc
        f (i, s) = f (i, false) := hcol i s
        _ = f ((i.val : Fin n), false) := by simp
        _ = f (0, false) := hnat i.val
    intro x y
    exact (hall x).trans (hall y).symm
  obtain ⟨l, hl, hcost⟩ := RailBridge.parity_tour r ends heven hconn
  refine ⟨l, hl, (hcost c hc h0 htri).trans ?_⟩
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, ends]
  have hnonneg : 0 ≤ c (b, false) (b, true) := by
    have h := htri (b, false) (b, true) (b, false)
    rw [h0, hc (b, true) (b, false)] at h
    linarith
  have hextra : c extra.1 extra.2 ≤ c (b, false) (b, true) := by
    by_cases h : v (b - 1) = u b
    · simp only [extra, h, ↓reduceIte, h0]
      exact hnonneg
    · simp only [extra, h, ↓reduceIte]
      exact le_rfl
  linarith

#print axioms ring_parity

end

end PrismBarrier
