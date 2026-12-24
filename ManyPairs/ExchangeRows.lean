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
    (hx : EvenState g X) (hy : EvenState g Y)
    (hx₀ : (X ∩ star g t).card = 0) (hy₂ : 2 < (Y ∩ star g t).card) :
    ∃ C ⊆ X ∆ Y, EvenState g C ∧
      (∑ v, missing (X ∆ C) (star g v)) + (∑ v, missing (Y ∆ C) (star g v)) <
        (∑ v, missing X (star g v)) + (∑ v, missing Y (star g v)) := by
  choose M hm hsafe using fun v =>
    exchange_star (X := X) (Y := Y) (S := star g v)
  let J := univ.filter fun v => v ≠ t ∧ M v ≠ ∅
  have hJ (v : ↥J) : v.val ≠ t ∧ M v.val ≠ ∅ := (mem_filter.mp v.property).2
  have hpos : ((X ∆ Y) ∩ star g t).Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (Y ∩ star g t).card by omega)
    obtain ⟨hey, hes⟩ := mem_inter.mp he
    exact ⟨e, mem_inter.mpr ⟨mem_symmDiff.mpr (.inr ⟨hey, fun hex =>
      (card_pos.mpr ⟨e, mem_inter.mpr ⟨hex, hes⟩⟩).ne' hx₀⟩), hes⟩⟩
  obtain ⟨C, hc, he, h₂, hmark⟩ := exchange_cycle (M := fun j : ↥J => M j.val)
    hl (even_delta hx hy) hpos Subtype.val_injective (fun j => (hJ j).1)
    (fun j => (hm j.val).resolve_left (hJ j).2)
  refine ⟨C, hc, he, ?_⟩
  rw [← sum_add_distrib, ← sum_add_distrib]
  have ht := exchange_star_strict hx₀ hy₂ hc h₂
  refine sum_lt_sum (fun v _ => ?_) ⟨t, mem_univ _, ht⟩
  by_cases hv : v = t
  · exact hv.symm ▸ ht.le
  apply hsafe v C hc (CycleMidpoint.degree_even he v)
  by_cases h : M v = ∅
  · simp [h]
  · exact hmark ⟨v, mem_filter.mpr ⟨mem_univ _, hv, h⟩⟩

/-- If one row misses a vertex, every row has degree at most two there.
The exchange leaves every edge count and the number of rows unchanged. -/
theorem balance_rows {I : Type} [Fintype I]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {X : I → Finset E} (hx : ∀ i, EvenState g (X i)) :
    ∃ Y : I → Finset E,
      (∀ i, EvenState g (Y i)) ∧
      (∀ e, (∑ i, if e ∈ Y i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ X i then 1 else 0) ∧
      ∀ v i j, (Y i ∩ star g v).card = 0 → (Y j ∩ star g v).card ≤ 2 := by
  let cost (A : Finset E) := ∑ v, missing A (star g v)
  obtain ⟨Y, hY, hc, hmin⟩ := row_minimum X (EvenState g) hx cost
  refine ⟨Y, hY, hc, ?_⟩
  intro v i j hi
  by_contra! hj
  have hne : i ≠ j := by
    rintro rfl
    omega
  obtain ⟨C, hsub, he, hlt⟩ := fewer_missing hl (hY i) (hY j) hi hj
  apply not_le.mpr hlt
  apply hmin i j hne _ _ (even_delta (hY i) he) (even_delta (hY j) he)
  intro e
  by_cases h : e ∈ C
  · rcases mem_symmDiff.mp (hsub h) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp [mem_symmDiff, h, a, b]
  · simp [mem_symmDiff, h]

#print axioms balance_rows

omit [Fintype V] in
/-- A balanced family with mean degree two covers the vertex in every row. -/
theorem covered_of_balance {I : Type} [Fintype I]
    {Y : I → Finset E} {v : V} (hbal : ∀ i j, (Y i ∩ star g v).card = 0 →
      (Y j ∩ star g v).card ≤ 2)
    (h : 2 * Fintype.card I ≤ ∑ i, (Y i ∩ star g v).card) (i : I) :
    (Y i ∩ star g v).Nonempty := by
  rw [← card_pos]
  by_contra! hzero
  have hzero' : (Y i ∩ star g v).card = 0 := Nat.eq_zero_of_le_zero hzero
  have hlt : (∑ j, (Y j ∩ star g v).card) < ∑ _j : I, 2 := by
    refine sum_lt_sum (fun j _ => hbal i j hzero') ⟨i, mem_univ _, by omega⟩
  exact not_lt.mpr h
    (by simpa only [sum_const, card_univ, smul_eq_mul, mul_comm] using hlt)

#print axioms covered_of_balance

/-- A loopless graph with cut size at least three has balanced spanning even rows. -/
theorem spanning_even_rows (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (hn : Nontrivial V) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3 * q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ i v, (X i ∩ star g v).Nonempty) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0 : ℕ) = q * 2 := by
  letI : Nontrivial V := hn
  obtain ⟨q, hq, D, hD, hfreq⟩ :=
    parity_counts hl hc ∅ (by simp) (fun _ => 2) (by simp)
  have heven : ∀ i, EvenState g (D i) := by
    intro i f
    simpa using hD i f
  obtain ⟨Y, hY, hcount, hbal⟩ := balance_rows hl heven
  have hstar (v : V) : 3 ≤ (star g v).card := by
    obtain ⟨u, hu⟩ := exists_ne v
    have hcut := hc (fun x => decide (x = v)) ⟨u, v, by simp [hu]⟩
    rw [star, card_filter]
    exact hcut.trans_eq (sum_congr rfl fun e _ => by simp [jump])
  have hmean (v : V) :
      2 * Fintype.card (Fin (3 * q)) ≤ ∑ i, (Y i ∩ star g v).card := by
    rw [sum_inter_counts]
    have hs : ∀ e ∈ star g v,
        (∑ i, if e ∈ Y i then 1 else 0 : ℕ) = q * 2 := by
      intro e _
      rw [hcount e, hfreq e]
    rw [sum_congr rfl hs, sum_const]
    simp only [Fintype.card_fin, nsmul_eq_mul]
    have hv := hstar v
    calc
      2 * (3 * q) = 3 * (2 * q) := by ring
      _ ≤ (star g v).card * (2 * q) := Nat.mul_le_mul_right (2 * q) hv
      _ = (star g v).card * (q * 2) := by ring
  refine ⟨q, hq, Y, hY, fun i v => covered_of_balance (hbal v) (hmean v) i, ?_⟩
  intro e
  rw [hcount e, hfreq e]

#print axioms spanning_even_rows

end
end RailBridge.Paired
