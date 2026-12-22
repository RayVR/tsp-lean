import PrismShoreTest

/-!
# No single terminal for the prism marks

The three root splits have equal mass. The ten cuts give a lower bound of 8/3
on the mean number of monochromatic stars. The edge rank test gives an upper bound of 7/3.
-/

namespace RailBridge.PrismStars
open Finset Paired

variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}

private theorem score_sum :
    (∑ i, p i * (score (x i) : ℝ)) =
      ∑ v, absent graph p x v := by
  have h (v) := missing_color_sum (p := p) (x := x) v (marks v).1
  unfold absent
  simp_rw [h,← mono_iff]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

private theorem threshold_sum
    (hs : ∀ k, (∑ i, if cutState (x i ∘ edges none) = k then p i else 0) = omitState 0 k) :
    (∑ i, p i * (threshold (cutState (x i ∘ edges none)) : ℝ)) = 8/3 := by
  calc
    _ = ∑ k, (∑ i, if cutState (x i ∘ edges none) = k then p i else 0) *
          (threshold k : ℝ) := by
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm (s := (univ : Finset (Fin 4)))]
      simp
    _ = _ := by
      simp only [hs,Fin.sum_univ_four]
      change (0:ℝ) * ↑(0:ℕ) + 1/3 * ↑(3:ℕ) + 1/3 * ↑(4:ℕ) + 1/3 * ↑(1:ℕ) = 8/3
      norm_num

/-- A single terminal cannot suffice. The test includes all eight choices. -/
theorem impossible (a r : V) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hx : ∀ i, Parity graph (x i))
    (hd : ∀ v, sep p x (left v) (right v) = 2/3)
    (hs : ∀ k, (∑ i, if cutState (x i ∘ edges none) = k then p i else 0) = omitState 0 k)
    (hm : ∀ v, v ≠ a → absent graph p x v = 1/3) :
    ¬ EdgeRank (interior graph r) p x := by
  intro hr
  have h0 : (∑ i, if cutState (x i ∘ edges none) = 0 then p i else 0) = 0 := hs 0
  have h := hr.star_allowance quartic ports hp
  rw [h0] at h
  change (∑ v, absent graph p x v) ≤ _ at h
  rw [← score_sum] at h
  have hl : (8:ℝ)/3 ≤ ∑ i, p i * (score (x i) : ℝ) := by
    rw [← threshold_sum hs]
    apply sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with he|hi
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lower _ (hx i)
      (hits_le_one hp ht hd hm i hi) (passes_of_rank hp hx hr h0 hm i hi))) (hp i)
  norm_num [V] at h
  linarith

#print axioms impossible
end RailBridge.PrismStars
