import ManyPairs.SixRows
import ManyPairs.SixRound
import TerminalSearch.RowPrice

/-!
# Five edge values suffice for fixed pairs and repairs
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E} {p : E → ℕ} {R : Finset E}

/-- A pair with total eight supplies at least one edge to every walk. -/
theorem sixth_price (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hp : ∀ e, 1 ≤ p e ∧ p e ≤ 5)
    (hb : ∀ v B, B = M v ∨ B = star g v \ M v →
      4 ≤ (∑ e ∈ B, p e) ∧ (∑ e ∈ B, p e) ≤ 8)
    (hc : ∀ X : Finset E, EvenState g X →
      (∀ v B, B = M v ∨ B = star g v \ M v →
        (∑ e ∈ B, p e) = 8 → (X ∩ B).Nonempty) →
      Connected g (X ∪ R)) (w : E → ℝ) :
    PaidWalks g w (2 * (∑ e, w e) - (1 / 2) *
      (∑ e, (if e ∈ R then 12 - (p e : ℝ) else (p e : ℝ)) * w e)) := by
  obtain ⟨q,hq,X,he,hf,hfee,hht⟩ := six_rows hg hl h6 hn hm hp hb
  have h := paid_of_frequency_rows hl (k := 6) (by decide) hq hf he
    (fun i => hc (X i) (he i) (hht i)) hfee w
  convert h using 1
  norm_num

#print axioms sixth_price

/-- Round all rates at once. Neither signed prices nor a fixed repair set
change the average cost identity. -/
theorem round_price {k : ℕ}
    (hk : 0 < k) (hp : ∀ e, k ≤ 6 * p e ∧ 6 * p e ≤ 5 * k)
    (R : Finset E) (w : E → ℝ) :
    ∃ b : E → ℕ,
      (∀ e, 1 ≤ b e ∧ b e ≤ 5) ∧
      (∀ e f, 2 * k ≤ 3 * (p e + p f) → 3 * (p e + p f) ≤ 4 * k →
        4 ≤ b e + b f ∧ b e + b f ≤ 8) ∧
      (∀ e f, 3 * (p e + p f) = 4 * k → b e + b f = 8) ∧
      (∀ e f, 3 * (p e + p f) = 2 * k → b e + b f = 4) ∧
      (k : ℝ) * (∑ e, (if e ∈ R then 12 - (b e : ℝ) else (b e : ℝ)) * w e) ≤
        6 * (∑ e, (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) * w e) := by
  obtain ⟨b,hb,hs,hl,h₈,h₄⟩ := sixth_round p hp
  let L (i : Fin k) := (∑ e, (if e ∈ R then 12 - (b i e : ℝ) else (b i e : ℝ)) * w e)
  have hL : (∑ i, L i) = 6 * (∑ e, (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) * w e) := by
    unfold L
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_mul, ← mul_assoc]
    have h : (∑ i, (b i e : ℝ)) = 6 * (p e : ℝ) := by exact_mod_cast hs e
    by_cases he : e ∈ R
    · simp only [if_pos he,sum_sub_distrib,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    · simp only [if_neg he,h]
  obtain ⟨i,_,hi⟩ := exists_min_image univ L ⟨⟨0,hk⟩,mem_univ _⟩
  refine ⟨b i,hb i,hl i,h₈ i,h₄ i,?_⟩
  rw [← hL]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) hi

#print axioms round_price

/-- The price test uses one rate from the five choices on each edge.
A fixed repair set and the required pair hits must guarantee connectivity. -/
theorem paid_of_pair_rates (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    {k : ℕ}
    (hk : 0 < k) (hp : ∀ e, k ≤ 6 * p e ∧ 6 * p e ≤ 5 * k)
    (hb : ∀ v B, B = M v ∨ B = star g v \ M v →
      2*k ≤ 3 * (∑ e ∈ B, p e) ∧ 3 * (∑ e ∈ B, p e) ≤ 4*k)
    (hc : ∀ X : Finset E, EvenState g X →
      (∀ v B, B = M v ∨ B = star g v \ M v →
        3 * (∑ e ∈ B, p e) = 4*k → (X ∩ B).Nonempty) →
      Connected g (X ∪ R)) (w : E → ℝ)
    (hw : 3 * (∑ e, (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) * w e) ≤
      2 * (k : ℝ) * ∑ e, w e) :
    PaidWalks g w 0 := by
  obtain ⟨b,hb₁,hb₂,hb₈,_,hcost⟩ := round_price hk hp R w
  have hpair (v : V) (B : Finset E) (hB : B = M v ∨ B = star g v \ M v) :
      (4 ≤ (∑ e ∈ B, b e) ∧ (∑ e ∈ B, b e) ≤ 8) ∧
        (3 * (∑ e ∈ B, p e) = 4*k → (∑ e ∈ B, b e) = 8) := by
    have hsize : B.card = 2 := by
      rcases hB with rfl|rfl
      · exact (hm v).2
      · rw [card_sdiff (hm v).1,hg.degree,(hm v).2]
    have h := hb v B hB
    obtain ⟨a,c,hne,rfl⟩ := card_eq_two.mp hsize
    simp only [sum_pair hne] at h ⊢
    exact ⟨hb₂ _ _ h.1 h.2,hb₈ _ _⟩
  have hf := sixth_price hg hl h6 hn hm hb₁ (fun v B h => (hpair v B h).1)
    (fun X he hh => hc X he fun v B h hi => hh v B h ((hpair v B h).2 hi)) w
  have ht : 0 ≤ 2 * (∑ e, w e) - (1 / 2) *
      (∑ e, (if e ∈ R then 12 - (b e : ℝ) else (b e : ℝ)) * w e) := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < (k : ℝ) by exact_mod_cast hk)
    linarith
  intro s hs
  obtain ⟨X,F,hl',he,hh,hw'⟩ := hf s hs
  exact ⟨X,F,hl',he,hh,le_trans
    (add_le_add_right (add_le_add_left ht _) _) hw'⟩

#print axioms paid_of_pair_rates

end
end RailBridge.Paired
