import ManyPairs.ExchangeCycle
import ManyPairs.ExchangeStar
import ManyPairs.RowMinimum
import PairFrequencies

/-!
# Balance degrees without a change of edge counts
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y : Finset E} {t : V}

omit [Fintype V] [DecidableEq V] in
private theorem even_delta (hx : EvenState g X) (hy : EvenState g Y) :
    EvenState g (X ∆ Y) := by
  intro f
  rw [sum_symmDiff, hx f, hy f, add_zero]

private theorem fewer_missing (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (hx : EvenState g X) (hy : EvenState g Y)
    (hx₀ : (X ∩ star g t).card = 0) (hy₄ : (Y ∩ star g t).card = 4) :
    ∃ C ⊆ X ∆ Y, EvenState g C ∧
      (∑ v, missing (X ∆ C) (star g v)) + (∑ v, missing (Y ∆ C) (star g v)) <
        (∑ v, missing X (star g v)) + (∑ v, missing Y (star g v)) := by
  choose M hm hsafe using fun v => exchange_star (hd v)
    (CycleMidpoint.degree_even hx v) (CycleMidpoint.degree_even hy v)
  let J := univ.filter fun v => v ≠ t ∧ M v ≠ ∅
  have hJ (v : ↥J) : v.val ≠ t ∧ M v.val ≠ ∅ := (mem_filter.mp v.property).2
  have hpos : ((X ∆ Y) ∩ star g t).Nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (Y ∩ star g t).card by omega)
    obtain ⟨hey,hes⟩ := mem_inter.mp he
    exact ⟨e,mem_inter.mpr ⟨mem_symmDiff.mpr (.inr ⟨hey,fun hex =>
      (card_pos.mpr ⟨e,mem_inter.mpr ⟨hex,hes⟩⟩).ne' hx₀⟩),hes⟩⟩
  obtain ⟨C,hc,he,h₂,hmark⟩ := exchange_cycle (M := fun j : ↥J => M j.val)
    hl (even_delta hx hy) hpos Subtype.val_injective (fun j => (hJ j).1)
    (fun j => (hm j.val).resolve_left (hJ j).2)
  refine ⟨C,hc,he,?_⟩
  rw [← sum_add_distrib, ← sum_add_distrib]
  have ht := exchange_star_strict hx₀ hy₄ hc h₂
  refine sum_lt_sum (fun v _ => ?_) ⟨t,mem_univ _,ht⟩
  by_cases hv : v = t
  · exact hv.symm ▸ ht.le
  apply hsafe v C hc (CycleMidpoint.degree_even he v)
  by_cases h : M v = ∅
  · simp [h]
  · exact hmark ⟨v,mem_filter.mpr ⟨mem_univ _,hv,h⟩⟩

/-- Each vertex has either no row of degree zero or no row of degree four.
The exchange leaves every edge count and the number of rows unchanged. -/
theorem balance_rows {I : Type} [Fintype I]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    {X : I → Finset E} (hx : ∀ i, EvenState g (X i)) :
    ∃ Y : I → Finset E,
      (∀ i, EvenState g (Y i)) ∧
      (∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ X i then 1 else 0) ∧
      ∀ v i j, (Y i ∩ star g v).card = 0 → (Y j ∩ star g v).card ≠ 4 := by
  let cost (A : Finset E) := ∑ v, missing A (star g v)
  obtain ⟨Y,hY,hc,hmin⟩ := row_minimum X (EvenState g) hx cost
  refine ⟨Y,hY,hc,?_⟩
  intro v i j hi hj
  have hne : i ≠ j := by rintro rfl; omega
  obtain ⟨C,hsub,he,hlt⟩ := fewer_missing hl hd (hY i) (hY j) hi hj
  apply not_le.mpr hlt
  apply hmin i j hne _ _ (even_delta (hY i) he) (even_delta (hY j) he)
  intro e
  by_cases h : e ∈ C
  · rcases mem_symmDiff.mp (hsub h) with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [mem_symmDiff,h,a,b]
  · simp [mem_symmDiff,h]

#print axioms balance_rows

omit [Fintype V] in
/-- The absence of a zero and four in different rows forces coverage at mean degree two. -/
theorem covered_of_balance {I : Type} [Fintype I]
    {Y : I → Finset E} (hY : ∀ i, EvenState g (Y i))
    {v : V} (hd : (star g v).card ≤ 4)
    (hbal : ∀ i j, (Y i ∩ star g v).card = 0 → (Y j ∩ star g v).card ≠ 4)
    (h : 2 * Fintype.card I ≤ ∑ i, (Y i ∩ star g v).card) (i : I) :
    (Y i ∩ star g v).Nonempty := by
  rw [← card_pos]
  by_contra! hzero
  have hlt : (∑ j, (Y j ∩ star g v).card) < ∑ _j : I, 2 := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,by omega⟩
    have h₁ := (card_le_card (inter_subset_right (s₁ := Y j))).trans hd
    have h₂ := hbal i j (by omega)
    obtain ⟨n,hn⟩ := CycleMidpoint.degree_even (hY j) v
    omega
  exact not_lt.mpr h (by simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using hlt)

#print axioms covered_of_balance

end
end RailBridge.Paired
