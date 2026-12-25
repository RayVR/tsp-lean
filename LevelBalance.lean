import TestBalance

/-!
# All positive price levels of one failed test

At a threshold, contract the free edges after root deletion.
The sum of the two component deficits has mean ρ times the number of
paid edges. Each nonempty subset of the paid edges must decrease
the mean by more than one sixth of its size when made free.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
  {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ}
  {c : (E → Bool) → ℝ} {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

omit [Fintype E] in
theorem count_repairs (H : I → Finset E) (p : I → ℝ) (P : Finset E) :
    (∑ i, p i * ((H i ∩ P).card : ℝ)) =
      ∑ e ∈ P, ∑ i, if e ∈ H i then p i else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul,mul_comm]

variable {W : Type} {G : E → W × W}

omit [DecidableEq V] in
theorem rank_bound_of_load (hall : Connected G univ)
    (hg : ∀ Y, Connected G Y ↔ Away g u Y) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i b, Away g u (color (x i) b ∪ H i))
    (hb : ∀ e, (∑ i, if e ∈ H i then p i else 0) ≤ ρ) (P : Finset E) :
    (∑ i, p i * ∑ b, (repairRank G (color (x i) b) P : ℝ)) ≤ ρ * P.card := by
  have hr (i) : (∑ b, (repairRank G (color (x i) b) P : ℝ)) ≤ ((H i ∩ P).card : ℝ) := by
    exact_mod_cast repair_rank_pair_le hall (fun b => (hg _).mpr (ha i b)) P
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hr i) (hp i)).trans ?_
  rw [count_repairs]
  simpa only [sum_const,nsmul_eq_mul,mul_comm ρ] using
    sum_le_sum (s := P) fun e _ => hb e

namespace BalancedTest

variable
    (h : BalancedTest g u r s w c ρ p x H) (hall : Connected G univ)
    (hg : ∀ Y, Connected G Y ↔ Away g u Y)
include h hall hg

theorem rank_bound (P : Finset E) :
    (∑ i, p i * ∑ b, (repairRank G (color (x i) b) P : ℝ)) ≤ ρ * P.card := by
  exact rank_bound_of_load hall hg h.mass.1 h.away h.bound P

variable [Fintype W] [DecidableEq W] [Nonempty W]

/-- The same distribution attains the bound at all positive levels. -/
theorem level_eq {l : ℝ} (hl : 0 ≤ l) {P : Finset E} (hp : ∀ e, e ∈ P ↔ l < w e) :
    (∑ i, p i * ∑ b, (repairRank G (color (x i) b) P : ℝ)) = ρ * P.card := by
  have he (i) : p i * (∑ b, (repairRank G (color (x i) b) P : ℝ)) =
      p i * ((H i ∩ P).card : ℝ) := by
    rcases (h.mass.1 i).eq_or_lt with h₀|hi
    · simp [← h₀]
    have hm := minimum_repair_level hall hl hp (fun b => (hg _).mpr (h.away i b))
      (fun D hD => h.cheapest i hi D (fun b => (hg _).mp (hD b)))
    rw [← Nat.cast_sum,hm]
  rw [sum_congr rfl (fun i _ => he i),count_repairs,
    sum_congr rfl (fun e he => h.paid e (hl.trans_lt ((hp e).mp he))),
    sum_const,nsmul_eq_mul,mul_comm]

/-- Each nonempty group of edges above a threshold must give a
strictly larger decrease in the mean deficit than its repair budget. -/
theorem rank_drop {l : ℝ} (hl : 0 ≤ l) {P : Finset E} (hp : ∀ e, e ∈ P ↔ l < w e)
    {K : Finset E} (hne : K.Nonempty) (hs : K ⊆ P) :
    (K.card : ℝ) / 6 <
      ∑ i, p i * ((∑ b, (repairRank G (color (x i) b) P : ℝ)) -
        ∑ b, (repairRank G (color (x i) b) (P \ K) : ℝ)) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [h.level_eq hall hg hl hp]
  have hh := h.rank_bound hall hg (P \ K)
  rw [card_sdiff hs,Nat.cast_sub (card_le_card hs)] at hh
  have hk : (0:ℝ) < K.card := by exact_mod_cast hne.card_pos
  linarith only [hh,mul_lt_mul_of_pos_right h.high hk]

/-- At any threshold, one can read the obstruction from component
labels in the two colors. -/
theorem level_labels {l : ℝ} (hl : 0 ≤ l)
    {P : Finset E} (hp : ∀ e, e ∈ P ↔ l < w e) (hne : P.Nonempty) :
    ∃ f : I × Bool → W → W,
      (∀ i e, e ∈ color (x i.1) i.2 ∨ e ∉ P → f i (G e).1 = f i (G e).2) ∧
      (∑ _ ∈ P, (1:ℝ)/6) < ∑ i, p i.1 * (((univ.image (f i)).card - 1 : ℕ) : ℝ) := by
  choose f hf hcard using fun i : I × Bool =>
    repair_rank_labels hall (color (x i.1) i.2) P
  refine ⟨f,hf,?_⟩
  simp only [hcard,Fintype.sum_prod_type,← mul_sum]
  rw [h.level_eq hall hg hl hp,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_lt_mul_of_pos_right h.high (by exact_mod_cast hne.card_pos)

end BalancedTest

#print axioms BalancedTest.level_eq
#print axioms BalancedTest.rank_drop
#print axioms BalancedTest.level_labels

end
end RailBridge.Paired
