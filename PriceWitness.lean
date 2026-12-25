import WeakTransfer

/-!
# The additional cost of a change to different colors

Each distribution that meets the edge budget has a row where every
replacement in its root position costs more than the initial allowance.
When the ordinary charges have nonpositive mean, more than a third of
the mass must resist all changes to different colors at the same cost.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {u : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {c : (E → Bool) → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}
    {a : J → ℝ} {y : J → E → Bool} {F : J → Finset E}

omit [Fintype V] in
/-- A single row resists all replacements in its position. The allowance
can vary with the row. Only its mean enters the lower bound. -/
theorem BalancedTest.witness (h : BalancedTest g u r s w c ρ p x H)
    (b : AffordableTest g u r s a y F) (B : J → ℝ) :
    ∃ i, 0 < a i ∧ ∃ k : Fin 3,
      (∃ j, allowedSplit s j ∧ cutState (y i ∘ r) = testState s j k) ∧
      ∀ z G, Parity g z → (∀ t, Away g u (color z t ∪ G)) →
        (∃ j, allowedSplit s j ∧ cutState (z ∘ r) = testState s j k) →
        6 * ρ - (∑ i, a i * B i) + B i ≤ 6 * (∑ d ∈ G, w d) + c z := by
  obtain ⟨d,hd,hs,hh⟩ := b.root.select b.mass B
  by_contra! hf
  choose z G he ha ht hcost using fun k => hf (d k) (hd k) k (hs k)
  let A (z : E → Bool) (G : Finset E) := 6 * (∑ d ∈ G, w d) + c z
  obtain ⟨j,Z,T,hZ,hle⟩ := test_of_independent he ha ht A
  have hlt := ((h.lower j Z T hZ).trans hle).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty fun k _ => hcost k)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hlt
  linarith only [hh,hlt]

omit [Fintype V] in
/-- Let a set contain each row with equal colors for which every
change to different colors costs more than the allowance. The price
of the comparison gives a lower bound on the mass of this set. -/
theorem BalancedTest.expensive_rows
    (h : BalancedTest g u r s w (fun z => c z + l * (2 - 3 * diff (z e) (z f))) ρ p x H)
    (b : AffordableTest g u r s a y F) (hc : (∑ i, a i * c (y i)) ≤ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (S : Finset J)
    (he : ∀ i, 0 < a i → i ∉ S → y i e = y i f →
      ∃ z G, Parity g z ∧ (∀ t, Away g u (color z t ∪ G)) ∧
        cutState (z ∘ r) = cutState (y i ∘ r) ∧ z e ≠ z f ∧
        6 * (∑ d ∈ G, w d) + c z ≤ 6 * (∑ d ∈ F i, w d) + c (y i) + ε)
    (hl : 0 ≤ l) :
    6 * ρ - 1 + l - ε ≤ (3 * l - ε) * ∑ i ∈ S, a i := by
  classical
  let B (i) := 6 * (∑ d ∈ F i, w d) + c (y i) + (ε - l) +
    if i ∈ S then 3 * l - ε else 0
  obtain ⟨i,hi,k,hs,hmin⟩ := h.witness b B
  have hb : 6 * ρ ≤ ∑ i, a i * B i := by
    by_cases hS : i ∈ S
    · have hh := hmin (y i) (F i) (b.even i) (b.away i) hs
      simp only [B,if_pos hS,diff] at hh ⊢
      split_ifs at hh <;> linarith only [hl,hh]
    by_cases hxy : y i e = y i f
    · obtain ⟨z,G,hz,ha,hr,hne,hcost⟩ := he i hi hS hxy
      have hh := hmin z G hz ha (by rw [hr]; exact hs)
      simp only [B,if_neg hS,diff,if_neg hne] at hh ⊢
      linarith only [hh,hcost]
    have hh := hmin (y i) (F i) (b.even i) (b.away i) hs
    simp only [B,if_neg hS,diff,if_neg hxy] at hh ⊢
    linarith only [hh,hε]
  have hv := (b.price h.prices.1).trans_eq h.prices.2
  simp only [B,mul_add,sum_add_distrib,mul_left_comm (a _) (6:ℝ),← mul_sum,mul_ite,
    mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,b.mass.2] at hb
  linarith only [hb,hv,hc]

#print axioms BalancedTest.witness
#print axioms BalancedTest.expensive_rows

end
end RailBridge.Paired
