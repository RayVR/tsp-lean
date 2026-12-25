import SwitchSigns
import LevelTrade

/-!
# The mean cost of a change on an even set

At each pair with nonzero coefficient, the two colors differ
with probability two thirds. Thus the signed price of the change
has a fixed mean. A repair can omit one edge of each color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {e : E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ} {Y : E → Bool}

theorem PairCharges.changed_mean (P : PairCharges g u C)
    (ht : ∀ v j, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3)
    (hy : Parity g Y) :
    9 * (∑ i, p i * P.changed Y (fun d => x i d ^^ Y d)) =
      2 * ∑ v, (C v (fun _ => false) - C v Y) := by
  have h0 : Parity g (fun _ => false) := fun _ => by simp
  simp only [changed,P.read _ _ h0,P.read _ _ hy,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases ha : P.a v j = 0
  · simp [ha]
  by_cases he : Y (P.d v 0) = Y (P.d v j.succ)
  · simp [he,diff]
  have heq (i) :
      (if (x i (P.d v 0) ^^ Y (P.d v 0)) = (x i (P.d v j.succ) ^^ Y (P.d v j.succ))
        then P.a v j else 0) = diff (x i (P.d v 0)) (x i (P.d v j.succ)) * P.a v j := by
    have hh : ∀ a b c d : Bool, c ≠ d → ((a ^^ c) = (b ^^ d) ↔ a ≠ b) := by decide
    by_cases h : x i (P.d v 0) = x i (P.d v j.succ)
    · simp [hh _ _ _ _ he,diff,h]
    simp [hh _ _ _ _ he,diff,h]
  rw [← mul_sum]
  simp only [if_neg he,heq,← mul_assoc,← sum_mul]
  have hi := ht v j ha
  unfold sep rate at hi
  rw [hi]
  simp only [diff,if_true,if_neg he]
  ring

/-- If a change decreases the mean state price, the cost of the
remaining edges must pay for that decrease. -/
theorem BalancedTest.switch_mean (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : BalancedTest g u r s w (fun y => ∑ t, C t y) ρ p x H)
    (hi : univ.image r = star g u) (P : PairCharges g u C)
    (ht : ∀ v j, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3)
    (hy : Parity g Y) (ho : ∀ e ∈ star g u, Y e = false) (he : Y e = true)
    {a b : E} (ha : Y a = true) (hb : Y b = true) {M : ℝ}
    (ha' : a ≠ e → M ≤ w a) (hb' : b ≠ e → M ≤ w b) :
    (∑ v, (C v Y - C v (fun _ => false))) ≤
      18 * ((1 - ρ) * (∑ f ∈ color Y true, w f) - w e - sep p x a b * M) := by
  let K := color Y true
  let z i d := x i d ^^ Y d
  let L := ∑ v, (C v (fun _ => false) - C v Y)
  have hb (i : I) : p i * (L + 6 * ((∑ f ∈ H i ∩ K, w f) + w e + diff (x i a) (x i b) * M)) ≤
      p i * (6 * (P.changed Y (z i) + ∑ f ∈ K, w f)) := by
    rcases (h.mass.1 i).eq_or_lt with h0|hp
    · simp [← h0]
    exact mul_le_mul_of_nonneg_left (h.switch_row hg hl hi P hy ho hp he ha hb ha' hb') hp.le
  have hsum := sum_le_sum (s := univ) fun i _ => hb i
  have hpaid : (∑ i, p i * ∑ f ∈ H i ∩ K, w f) = (∑ f ∈ K, w f) * ρ := by
    rw [repair_load,sum_mul,← sum_subset (subset_univ K) (f := fun e =>
      w e * ∑ j, if e ∈ H j ∩ K then p j else 0) (fun e _ he => by simp [he])]
    refine sum_congr rfl fun f hf => ?_
    rcases (h.prices.1 f).eq_or_lt with hz|hp
    · simp [← hz]
    simp only [mem_inter,hf,and_true,h.paid f hp]
  simp only [mul_add,mul_left_comm (p _) (6:ℝ),sum_add_distrib,← mul_sum,← sum_mul,
    h.mass.2,one_mul,hpaid] at hsum
  have hm := P.changed_mean ht hy
  unfold z L K at hsum
  rw [sum_sub_distrib] at hm hsum ⊢
  unfold sep rate
  simp only [← mul_assoc,← sum_mul] at hsum
  linarith only [hsum,hm]

#print axioms PairCharges.changed_mean
#print axioms BalancedTest.switch_mean

end
end RailBridge.Paired
