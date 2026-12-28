import PivotalEdges

/-!
# A quadratic bound on a mean cost

Select each element independently with probability one minus q.
Compare the cost with the total saving from individual additions.
The comparison uses the derivative of an event probability.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def meanCost (f : Finset I → ℕ) (q : ℝ) :=
  ∑ X, draw q X * (f X : ℝ)

private theorem mean_deriv (f : Finset I → ℕ) (hf : Antitone f)
    {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    ∃ a, HasDerivAt (meanCost f) a q ∧
      q * a = ∑ X, draw q X * ∑ i, ((f X : ℝ) - f (insert i X)) := by
  suffices ∀ n, (∀ X, f X ≤ n) → ∃ a, HasDerivAt (meanCost f) a q ∧
      q * a = ∑ X, draw q X * ∑ i, ((f X : ℝ) - f (insert i X)) from
    this (f ∅) (fun X => hf (empty_subset X))
  intro n
  induction n generalizing f with
  | zero =>
    intro h
    have hz : f = fun _ => 0 := funext fun X => Nat.eq_zero_of_le_zero (h X)
    rw [hz]
    refine ⟨0, ?_, by simp⟩
    unfold meanCost
    simpa using hasDerivAt_const q (0 : ℝ)
  | succ n ih =>
    intro h
    let g (X : Finset I) := f X - 1
    have hg : Antitone g := fun _ _ h => Nat.sub_le_sub_right (hf h) _
    obtain ⟨a,ha,ha'⟩ := ih g hg (fun X => by unfold g; have := h X; omega)
    obtain ⟨b,hb,hb'⟩ := mass_deriv (fun X => f X = 0)
      (fun _ _ h hz => Nat.eq_zero_of_le_zero ((hf h).trans hz.le)) hq h1
    have decomp : meanCost f = fun t =>
        meanCost g t + 1 - mass (draw t) (fun X => f X = 0) := by
      funext t
      rw [← draw_sum (E := I) t, meanCost, meanCost, mass, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun X _ => ?_
      by_cases he : f X = 0
      · simp [g,he]
      rw [if_neg he]
      unfold g
      rw [Nat.cast_sub (by omega : 1 ≤ f X)]
      push_cast
      ring
    refine ⟨a-b, decomp ▸ ?_, ?_⟩
    · simpa only [add_zero] using (ha.add_const 1).sub hb
    rw [show q * (a-b) = q*a + -q*b by ring,ha',hb',← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [← mul_add, card_filter, Nat.cast_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have := hf (subset_insert i X)
    by_cases he : f X = 0
    · have hi := Nat.eq_zero_of_le_zero (this.trans he.le)
      simp [g,he,hi]
    unfold g
    rw [Nat.cast_sub (by omega : 1 ≤ f X)]
    by_cases hi : f (insert i X) = 0
    · simp [hi,he]
    rw [Nat.cast_sub (by omega : 1 ≤ f (insert i X))]
    simp [hi]


omit [DecidableEq I] in
private theorem mean_continuous (f : Finset I → ℕ) : Continuous (meanCost f) := by
  unfold meanCost
  refine continuous_finset_sum _ fun X _ => ?_
  unfold draw
  fun_prop

omit [DecidableEq I] in
private theorem mean_one (f : Finset I → ℕ) : meanCost f 1 = f ∅ := by
  rw [meanCost,sum_eq_single ∅]
  · simp [draw]
  · intro X _ h
    have hx : X.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    simp [draw,zero_pow hx]
  · simp

omit [DecidableEq I] in
private theorem mean_half (f : Finset I → ℕ) :
    (Fintype.card (Finset I) : ℝ) * meanCost f (1/2) = (∑ X, f X : ℕ) := by
  rw [meanCost,mul_sum,Nat.cast_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_assoc,draw,show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,
    Nat.add_sub_of_le (card_le_univ X),Fintype.card_finset]
  push_cast
  rw [← mul_pow]
  norm_num

/-- Bound the mean from the cost at the empty set and the sum of the decreases. -/
theorem half_selection (f : Finset I → ℕ) (hf : Antitone f) (b c : ℕ)
    (h0 : 4 * f ∅ ≤ b + 2*c)
    (hstep : ∀ X, 4 * f X ≤ b + 2 * ∑ i, (f X - f (insert i X))) :
    8 * (∑ X, f X) ≤ Fintype.card (Finset I) * (2*b+c) := by
  let B : ℝ → ℝ := fun t => -((b:ℝ)/4 + c/2 * t^2)
  have hB : Continuous B := by unfold B; fun_prop
  have h1 : B 1 ≤ -meanCost f 1 := by
    rw [mean_one]
    have h : 4 * (f ∅ : ℝ) ≤ b + 2*(c:ℝ) := by exact_mod_cast h0
    unfold B
    linarith
  have hcomp := scalar_compare (F := fun t => -meanCost f t)
    (C := fun _ => -(b:ℝ)/4) (r := 2) (mean_continuous f).neg hB h1
  have main : B (1/2) ≤ -meanCost f (1/2) := by
    refine hcomp ?_ _ (by norm_num) (by norm_num)
    intro q hq hq'
    obtain ⟨a,ha,ha'⟩ := mean_deriv f hf hq hq'
    refine ⟨-a,-((c:ℝ)/2*(2*q)),ha.neg, ?_, ?_, ?_⟩
    · simpa [B] using (((hasDerivAt_pow 2 q).const_mul ((c:ℝ)/2)).const_add ((b:ℝ)/4)).neg
    · have hs := sum_le_sum (s := (univ : Finset (Finset I))) (fun X _ =>
        mul_le_mul_of_nonneg_left (show 4 * (f X : ℝ) ≤ b +
           2 * ∑ i, ((f X:ℝ) - f (insert i X)) by
             have h := hstep X
             have hcast : ∀ i, (f X:ℝ) - f (insert i X) = ((f X - f (insert i X) : ℕ) : ℝ) :=
               fun i => (Nat.cast_sub (hf (subset_insert i X))).symm
             simp_rw [hcast,← Nat.cast_sum]
             exact (show (4:ℝ) * f X ≤ (b:ℝ) +
                 2*((∑ i, (f X - f (insert i X)) : ℕ) : ℝ) by exact_mod_cast h))
          (draw_nonneg hq.le hq'.le X))
      simp only [mul_add, mul_left_comm (draw q _) (4:ℝ),
        mul_left_comm (draw q _) (2:ℝ),sum_add_distrib, ← mul_sum, ← sum_mul, draw_sum] at hs
      unfold meanCost
      push_cast
      linarith
    · unfold B
      push_cast
      linarith
  unfold B at main
  have hmul := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg (α := ℝ) (Fintype.card (Finset I)))
  rw [mul_neg,mul_neg,mean_half] at hmul
  exact_mod_cast (show (8:ℝ)*((∑ X, f X : ℕ) : ℝ) ≤
      Fintype.card (Finset I) * (2*(b:ℝ)+c) by linarith)

#print axioms half_selection

end
end RailBridge.SquareSwitch
