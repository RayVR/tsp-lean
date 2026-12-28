import SquareSwitch.CostCurve
import Mathlib.Data.Finset.Interval

/-!
# Two types of choice on a finite set

On the set D, bound the sum of two opposite charges.
Elsewhere use a decrease in the score to pay each charge.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_flips {α : Type} [AddCommMonoid α] (D : Finset I) (f : Finset I → α) :
    ∑ X, f (X ∆ D) = ∑ X, f X :=
  Equiv.sum_comp (Equiv.ofBijective (fun X => X ∆ D)
    (Function.Involutive.bijective fun X => symmDiff_symmDiff_cancel_right D X)) f

private def pick (D S T : Finset I) := (S \ D) ∪ (T ∩ D)

omit [Fintype I] in
private theorem pick_twice (D S T : Finset I) :
    pick D (pick D S T) (pick D T S) = S := by
  ext i
  by_cases hi : i ∈ D <;> simp [pick,hi]

private theorem sum_pick (D : Finset I) (f : Finset I → ℕ) :
    (∑ S, ∑ T, f (pick D S T)) = Fintype.card (Finset I) * ∑ S, f S := by
  let e (p : Finset I × Finset I) := (pick D p.1 p.2,pick D p.2 p.1)
  have he : Function.Involutive e := fun p => by simp [e,pick_twice]
  have h := Equiv.sum_comp (Equiv.ofBijective e he.bijective) (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa [e,← mul_sum] using h

omit [Fintype I] in
private theorem pick_insert (D S T : Finset I) {i : I} (hi : i ∉ D) :
    pick D (insert i S) T = insert i (pick D S T) := by
  ext j
  by_cases he : j = i
  · simp [he,pick,hi]
  simp [pick,he]

omit [Fintype I] in
private theorem pick_flip (D S T : Finset I) {i : I} (hi : i ∈ D) :
    pick D S (T ∆ {i}) = pick D S T ∆ {i} := by
  ext j
  by_cases he : j = i
  · simp [pick,he,mem_symmDiff,hi]
  simp [pick,he,mem_symmDiff]

private def score (D : Finset I) (f : Finset I → ℕ) (S : Finset I) :=
  2 * ∑ T, f (pick D S T)

variable {f : Finset I → ℕ} {g : Finset I → I → ℕ} {D : Finset I}

private theorem saves (hi : ∀ A i, i ∉ D → g A i + f (insert i A) ≤ f A)
    (S : Finset I) {i : I} (he : i ∉ D) :
    2 * (∑ T, g (pick D S T) i) + score D f (insert i S) ≤ score D f S := by
  unfold score
  simp_rw [pick_insert D S _ he]
  rw [← mul_add,← sum_add_distrib]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun T _ => hi _ _ he)

private theorem fewer (hi : ∀ A i, i ∉ D → g A i + f (insert i A) ≤ f A) :
    Antitone (score D f) := by
  refine antitone_iff_forall_insert_le.mpr fun S i _ => ?_
  by_cases h : i ∈ D
  · have hh (T) : pick D (insert i S) T = pick D S T := by
      ext j
      by_cases he : j = i <;> simp [pick,he,h]
    simp [score,hh]
  have := saves hi S h
  omega

private theorem halves {p : I → ℕ} (hx : ∀ A i, i ∈ D → 2 * (g A i + g (A ∆ {i}) i) ≤ p i)
    (S : Finset I) {i : I} (he : i ∈ D) :
    4 * (∑ T, g (pick D S T) i) ≤ Fintype.card (Finset I) * p i := by
  rw [show 4 = 2 * 2 from rfl, mul_assoc]
  conv_lhs => rhs; rw [two_mul]
  conv_lhs => rhs; rhs; rw [← sum_flips {i} (fun T => g (pick D S T) i)]
  simp_rw [pick_flip D S _ he]
  rw [← sum_add_distrib,mul_sum]
  simpa using sum_le_sum (s := univ) (fun T _ => hx (pick D S T) i he)

/-- Both types of position have the same allowance per unit of cost. -/
theorem mean_bound (p : I → ℕ)
    (hcut : ∀ A, 2 * f A ≤ ∑ i, g A i)
    (hx : ∀ A i, i ∈ D → 2 * (g A i + g (A ∆ {i}) i) ≤ p i)
    (hi : ∀ A i, i ∉ D → g A i + f (insert i A) ≤ f A)
    (hp : ∀ A i, i ∉ D → g A i ≤ p i) :
    8 * (∑ A, f A) ≤ Fintype.card (Finset I) * ∑ i, p i := by
  let N := Fintype.card (Finset I)
  let b (i : I) := if i ∈ D then N * p i else 0
  let c (i : I) := if i ∈ D then 0 else 2 * (N * p i)
  have hb (S : Finset I) : 4 * score D f S ≤ ∑ i, 4 * ∑ T, g (pick D S T) i := by
    unfold score
    rw [← mul_sum]
    conv_lhs => rhs; rw [mul_sum]
    conv_rhs => rhs; rw [sum_comm]
    exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => hcut _)
  have h0 : 4 * score D f ∅ ≤ (∑ i, b i) + 2 * ∑ i, c i := by
    refine (hb ∅).trans ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h : i ∈ D
    · have hu := halves hx ∅ h
      simp only [b,c,if_pos h]
      unfold N
      omega
    have hs := sum_le_sum (s := univ) (fun T _ => hp (pick D ∅ T) i h)
    rw [sum_const,card_univ,smul_eq_mul] at hs
    simp only [b,c,if_neg h]
    unfold N
    omega
  have step (S) : 4 * score D f S ≤ (∑ i, b i) +
      2 * ∑ i, (score D f S - score D f (insert i S)) := by
    refine (hb S).trans ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h : i ∈ D
    · have hu := halves hx S h
      simp only [b,if_pos h]
      unfold N
      omega
    have := saves hi S h
    omega
  have h := half_selection _ (fewer hi) _ _ h0 step
  have heq : 2*(∑ i, b i) + ∑ i, c i = N * (2 * ∑ i, p i) := by
    rw [mul_sum,← sum_add_distrib,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : i ∈ D <;> simp [b,c,he,mul_left_comm]
  rw [heq] at h
  simp only [score,← mul_sum,sum_pick] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Fintype.card (Finset I) by positivity)
  unfold N at h
  convert h using 1 <;> ring

#print axioms mean_bound

end
end RailBridge.SquareSwitch
