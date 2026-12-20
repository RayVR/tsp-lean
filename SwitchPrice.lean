import SwitchCost

/-!
# Local price bounds on a pentagon

Each port of a pentagon has two switch prices and one fee.
For two different ports, the sum of the two charges is not more than `4 / 3` of the total cost.
-/

namespace CircuitSwitch

open Finset

noncomputable section

def fee (s : Fin 5 → ℝ) (j : Fin 5) : ℝ :=
  min (s (j + 4)) (s j)

def price (s : Fin 5 → ℝ) (j : Fin 5) (b : Bool) : ℝ :=
  if b then s (j + 1) + s (j + 3) + fee s j else s (j + 4) + s j + s (j + 2)

private def credit (s : Fin 5 → ℝ) (j : Fin 5) : ℝ :=
  min (|s (j + 4) - s j| + s (j + 2)) (s (j + 1) + s (j + 3) - fee s j)

private lemma three_charge (h t : ℝ) :
    3 * charge h t = 2 * (h + t) - min h t := by
  unfold charge
  rcases le_total h t with hlt | htl
  · rw [min_eq_left hlt, abs_of_nonpos (sub_nonpos.mpr hlt)]
    linarith
  · rw [min_eq_right htl, abs_of_nonneg (sub_nonneg.mpr htl)]
    linarith

private lemma add_sub_two_min (x y : ℝ) :
    x + y - 2 * min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

private lemma sum_shift (s : Fin 5 → ℝ) (j : Fin 5) :
    s j + s (j + 1) + s (j + 2) + s (j + 3) + s (j + 4) = ∑ i, s i := by
  have h : (∑ i : Fin 5, s (j + i)) = ∑ i, s i :=
    Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ => rfl
  rw [← h, Fin.sum_univ_five]
  simp only [add_zero]

private lemma three_charge_price (s : Fin 5 → ℝ) (j : Fin 5) :
    3 * charge (price s j false) (price s j true) =
      2 * (∑ i, s i) - credit s j := by
  rw [three_charge]
  have hsum : price s j false + price s j true = (∑ i, s i) + fee s j := by
    simp only [price, Bool.false_eq_true, ↓reduceIte]
    linarith [sum_shift s j]
  have hmin : min (price s j false) (price s j true) - 2 * fee s j = credit s j := by
    rw [← min_sub_sub_right]
    simp only [price, Bool.false_eq_true, ↓reduceIte, credit]
    congr 1
    · unfold fee
      linarith [add_sub_two_min (s (j + 4)) (s j)]
    · linarith
  linarith

private lemma add_min_nonneg {u₁ v₁ u₂ v₂ : ℝ}
    (h1 : 0 ≤ u₁ + u₂) (h2 : 0 ≤ u₁ + v₂) (h3 : 0 ≤ v₁ + u₂) (h4 : 0 ≤ v₁ + v₂) :
    0 ≤ min u₁ v₁ + min u₂ v₂ := by
  rcases min_choice u₁ v₁ with h | h <;> rcases min_choice u₂ v₂ with h' | h' <;>
    rw [h, h'] <;> assumption

private lemma pair_adj_reals {a b c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ min (|e - a| + c) (b + d - min e a) + min (|a - b| + d) (c + e - min a b) := by
  refine add_min_nonneg ?_ ?_ ?_ ?_
  · linarith [abs_nonneg (e - a), abs_nonneg (a - b)]
  · linarith [neg_le_abs (e - a), min_le_left a b]
  · linarith [le_abs_self (a - b), min_le_right e a]
  · linarith [min_le_left e a, min_le_right a b]

private lemma pair_dist2_reals {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ min (|e - a| + c) (b + d - min e a) + min (|b - c| + e) (d + a - min b c) := by
  refine add_min_nonneg ?_ ?_ ?_ ?_
  · linarith [abs_nonneg (e - a), abs_nonneg (b - c)]
  · linarith [abs_nonneg (e - a), min_le_right b c]
  · linarith [abs_nonneg (b - c), min_le_left e a]
  · linarith [min_le_right e a, min_le_left b c]

private lemma credit_shift (s : Fin 5 → ℝ) (j r : Fin 5) :
    credit (fun i => s (j + i)) r = credit s (j + r) := by
  simp only [credit, fee, add_assoc]

private lemma credit_adj (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i) (j : Fin 5) :
    0 ≤ credit s j + credit s (j + 1) := by
  let t : Fin 5 → ℝ := fun i => s (j + i)
  have h0 : credit s j = credit t 0 := by simpa [t] using (credit_shift s j 0).symm
  have h1 : credit s (j + 1) = credit t 1 := (credit_shift s j 1).symm
  rw [h0, h1]
  simpa [credit, fee] using pair_adj_reals (a := t 0) (b := t 1) (e := t 4) (hs (j + 2)) (hs (j + 3))

private lemma credit_dist2 (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i) (j : Fin 5) :
    0 ≤ credit s j + credit s (j + 2) := by
  let t : Fin 5 → ℝ := fun i => s (j + i)
  have h0 : credit s j = credit t 0 := by simpa [t] using (credit_shift s j 0).symm
  have h2 : credit s (j + 2) = credit t 2 := (credit_shift s j 2).symm
  rw [h0, h2]
  simpa [credit, fee, t] using
    pair_dist2_reals (hs (j + 0)) (hs (j + 1)) (hs (j + 2)) (hs (j + 3)) (hs (j + 4))

private lemma credit_pair (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i) {j k : Fin 5} (hne : j ≠ k) :
    0 ≤ credit s j + credit s k := by
  have hd : k = j + (k - j) := (add_sub_cancel j k).symm
  generalize k - j = d at hd
  fin_cases d <;> dsimp only at hd
  · simp at hd
    exact (hne hd.symm).elim
  · rw [hd]
    exact credit_adj s hs j
  · rw [hd]
    exact credit_dist2 s hs j
  · have hjk : j = k + 2 := by
      rw [hd, add_assoc]
      change j = j + (3 + 2 : Fin 5)
      simp
    rw [hjk, add_comm]
    exact credit_dist2 s hs k
  · have hjk : j = k + 1 := by
      rw [hd, add_assoc]
      change j = j + (4 + 1 : Fin 5)
      simp
    rw [hjk, add_comm]
    exact credit_adj s hs k

theorem price_pair (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i) {j k : Fin 5} (hne : j ≠ k) :
    3 * (charge (price s j false) (price s j true) + charge (price s k false) (price s k true)) ≤
      4 * ∑ i, s i := by
  have hj := three_charge_price s j
  have hk := three_charge_price s k
  have hpair := credit_pair s hs hne
  linarith

#print axioms price_pair

/-- A bridge has capacity one third. The two other fees pay for this capacity on average. -/
private theorem credit_fee (s : Fin 5 → ℝ) (j : Fin 5) :
    fee s (j + 2) + fee s (j + 4) ≤ credit s j + fee s j := by
  have he : fee s (j + 2) = min (s (j + 1)) (s (j + 2)) := by
    unfold fee
    rw [add_assoc, show (2 + 4 : Fin 5) = 1 by decide]
  have hd : fee s (j + 4) = min (s (j + 3)) (s (j + 4)) := by
    unfold fee
    rw [add_assoc, show (4 + 4 : Fin 5) = 3 by decide]
  rw [he, hd, credit, ← sub_le_iff_le_add]
  refine le_min ?_ ?_
  · have h : s (j + 4) ≤ |s (j + 4) - s j| + fee s j := by
      rw [fee, add_min]
      exact le_min (le_add_of_nonneg_left (abs_nonneg _)) (by linarith [le_abs_self (s (j+4) - s j)])
    linarith [min_le_right (s (j+1)) (s (j+2)), min_le_right (s (j+3)) (s (j+4))]
  · exact sub_le_sub (add_le_add (min_le_left _ _) (min_le_left _ _)) le_rfl

/-- The price includes one third of the cost of a bridge at the marked port. -/
def bridgeCharge (s : Fin 5 → ℝ) (j : Fin 5) : ℝ :=
  charge (price s j false) (price s j true) + 1 / 3 * fee s j

theorem bridgeCharge_sum (s : Fin 5 → ℝ) :
    3 * (∑ j, bridgeCharge s j) ≤ 10 * ∑ j, s j := by
  have h := sum_le_sum (s := univ) fun j _ => credit_fee s j
  have shift (a : Fin 5) : (∑ j, fee s (j + a)) = ∑ j, fee s j :=
    Equiv.sum_comp (Equiv.addRight a) (fee s)
  rw [sum_add_distrib, sum_add_distrib, shift, shift] at h
  have hp := sum_congr (s₁ := univ) rfl fun j _ => three_charge_price s j
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  norm_num at hp
  unfold bridgeCharge
  rw [sum_add_distrib, ← mul_sum]
  linarith

#print axioms bridgeCharge_sum

end
end CircuitSwitch
