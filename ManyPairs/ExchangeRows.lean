import ManyPairs.ExchangeCycle
import ManyPairs.ExchangeStar
import ManyPairs.RowMinimum
import PairFrequencies

/-!
# Balance rows with a fixed parity offset
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] in
private theorem even_delta {X Y : Finset E} (hx : EvenState g X) (hy : EvenState g Y) :
    EvenState g (X ∆ Y) := by
  intro f
  rw [sum_symmDiff, hx f, hy f, add_zero]

private theorem fewer_missing_of_delta {A B : Finset E} {t : V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hab : EvenState g (A ∆ B))
    (ha₀ : (A ∩ star g t).card = 0) (hb₂ : 2 < (B ∩ star g t).card) :
    ∃ C ⊆ A ∆ B, EvenState g C ∧
      (∑ v, missing (A ∆ C) (star g v)) + (∑ v, missing (B ∆ C) (star g v)) <
        (∑ v, missing A (star g v)) + (∑ v, missing B (star g v)) := by
  choose M hm hsafe using fun v =>
    exchange_star (X := A) (Y := B) (S := star g v)
  let J := univ.filter fun v => v ≠ t ∧ M v ≠ ∅
  have hJ (v : ↥J) : v.val ≠ t ∧ M v.val ≠ ∅ := (mem_filter.mp v.property).2
  have hpos : ((A ∆ B) ∩ star g t).Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (B ∩ star g t).card by omega)
    obtain ⟨heb, hes⟩ := mem_inter.mp he
    exact ⟨e, mem_inter.mpr ⟨mem_symmDiff.mpr (.inr ⟨heb, fun hea =>
      (card_pos.mpr ⟨e, mem_inter.mpr ⟨hea, hes⟩⟩).ne' ha₀⟩), hes⟩⟩
  obtain ⟨C, hc, he, h₂, hmark⟩ := exchange_cycle (M := fun j : ↥J => M j.val)
    hl hab hpos Subtype.val_injective (fun j => (hJ j).1)
    (fun j => (hm j.val).resolve_left (hJ j).2)
  refine ⟨C, hc, he, ?_⟩
  rw [← sum_add_distrib, ← sum_add_distrib]
  have ht := exchange_star_strict ha₀ hb₂ hc h₂
  refine sum_lt_sum (fun v _ => ?_) ⟨t, mem_univ _, ht⟩
  by_cases hv : v = t
  · exact hv.symm ▸ ht.le
  apply hsafe v C hc (CycleMidpoint.degree_even he v)
  by_cases h : M v = ∅
  · simp [h]
  · exact hmark ⟨v, mem_filter.mpr ⟨mem_univ _, hv, h⟩⟩

private theorem balance_rows_offset {I : Type} [Fintype I]
    (hl : ∀ e, (g e).1 ≠ (g e).2) (W : Finset E)
    {A : I → Finset E} (ha : ∀ i, EvenState g (W ∆ A i)) :
    ∃ Z : I → Finset E,
      (∀ i, EvenState g (W ∆ Z i)) ∧
      (∀ e, (∑ i, if e ∈ Z i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ A i then 1 else 0) ∧
      ∀ v i j, (Z i ∩ star g v).card = 0 → (Z j ∩ star g v).card ≤ 2 := by
  let cost (S : Finset E) := ∑ v, missing S (star g v)
  obtain ⟨Z, hZ, hc, hmin⟩ := row_minimum A (fun S => EvenState g (W ∆ S)) ha cost
  refine ⟨Z, hZ, hc, ?_⟩
  intro v i j hi
  by_contra! hj
  have hij : i ≠ j := by
    rintro rfl
    omega
  have hd := even_delta (hZ i) (hZ j)
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff] at hd
  obtain ⟨C, hsub, he, hlt⟩ := fewer_missing_of_delta hl hd hi hj
  apply not_le.mpr hlt
  apply hmin i j hij _ _ (by rw [← symmDiff_assoc]; exact even_delta (hZ i) he)
    (by rw [← symmDiff_assoc]; exact even_delta (hZ j) he)
  intro e
  by_cases h : e ∈ C
  · rcases mem_symmDiff.mp (hsub h) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp [mem_symmDiff, h, a, b]
  · simp [mem_symmDiff, h]

/-- If one row misses a vertex, every row has degree at most two there.
The exchange leaves every edge count and the number of rows unchanged. -/
theorem balance_rows {I : Type} [Fintype I]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : I → Finset E} (ha : ∀ i, EvenState g (A i)) :
    ∃ Z : I → Finset E,
      (∀ i, EvenState g (Z i)) ∧
      (∀ e, (∑ i, if e ∈ Z i then 1 else 0 : ℕ) =
        ∑ i, if e ∈ A i then 1 else 0) ∧
      ∀ v i j, (Z i ∩ star g v).card = 0 → (Z j ∩ star g v).card ≤ 2 := by
  have hempty (S : Finset E) : ∅ ∆ S = S := by
    ext e
    simp [mem_symmDiff]
  obtain ⟨Z, hZ, hc, hbal⟩ := balance_rows_offset hl ∅ (A := A)
    (fun i => by rw [hempty]; exact ha i)
  exact ⟨Z, fun i => by simpa only [hempty] using hZ i, hc, hbal⟩

#print axioms balance_rows

omit [Fintype V] in
/-- A balanced family with mean degree two covers the vertex in every row. -/
theorem covered_of_balance {I : Type} [Fintype I]
    {Z : I → Finset E} {v : V} (hbal : ∀ i j, (Z i ∩ star g v).card = 0 →
      (Z j ∩ star g v).card ≤ 2)
    (h : 2 * Fintype.card I ≤ ∑ i, (Z i ∩ star g v).card) (i : I) :
    (Z i ∩ star g v).Nonempty := by
  rw [← card_pos]
  by_contra! hzero
  have hzero' : (Z i ∩ star g v).card = 0 := Nat.eq_zero_of_le_zero hzero
  have hlt : (∑ j, (Z j ∩ star g v).card) < ∑ _j : I, 2 := by
    refine sum_lt_sum (fun j _ => hbal i j hzero') ⟨i, mem_univ _, by omega⟩
  exact not_lt.mpr h
    (by simpa only [sum_const, card_univ, smul_eq_mul, mul_comm] using hlt)

#print axioms covered_of_balance

/-- Split an even set into two balanced rows while one row has a prescribed parity. -/
theorem balance_preserving_parity (hl : ∀ e, (g e).1 ≠ (g e).2)
    {D X : Finset E} (hd : EvenState g D) (hx : X ⊆ D) :
    ∃ Y ⊆ D, EvenState g (X ∆ Y) ∧ ∀ v,
      4 ≤ (D ∩ star g v).card →
        (Y ∩ star g v).Nonempty ∧ ((D \ Y) ∩ star g v).Nonempty := by
  let A : Bool → Finset E := fun b => if b then X else D \ X
  have ha : ∀ b, EvenState g (X ∆ A b) := by
    intro b
    cases b
    · simpa [A, symmDiff_sdiff_eq_sup, sup_eq_union,
        union_eq_right.mpr hx] using hd
    · simp [A, EvenState]
  obtain ⟨Z, hZ, hcount, hbal⟩ := balance_rows_offset hl X ha
  have hinit (e : E) :
      (∑ b : Bool, if e ∈ A b then 1 else 0 : ℕ) = if e ∈ D then 1 else 0 := by
    rw [Fintype.sum_bool]
    by_cases heX : e ∈ X
    · have heD := hx heX
      simp [A, heX, heD]
    · by_cases heD : e ∈ D <;> simp [A, heX, heD]
  have hother : Z false = D \ Z true := by
    ext e
    have hc := hcount e
    rw [hinit] at hc
    simp only [Fintype.sum_bool] at hc
    by_cases hf : e ∈ Z false <;> by_cases ht : e ∈ Z true <;>
      by_cases hd' : e ∈ D <;> simp [hf, ht, hd'] at hc ⊢
  have hsub : Z true ⊆ D := by
    intro e he
    have hc := hcount e
    rw [hinit] at hc
    simp only [Fintype.sum_bool] at hc
    by_contra hd'
    simp [he, hd'] at hc
  refine ⟨Z true, hsub, hZ true, fun v hv => ?_⟩
  have hmean : 2 * Fintype.card Bool ≤ ∑ b, (Z b ∩ star g v).card := by
    rw [sum_inter_counts]
    have he (e : E) (he : e ∈ star g v) :
        (∑ b, if e ∈ Z b then 1 else 0 : ℕ) = if e ∈ D then 1 else 0 := by
      rw [hcount e, hinit e]
    calc
      2 * Fintype.card Bool = 4 := by decide
      _ ≤ (D ∩ star g v).card := hv
      _ = (star g v ∩ D).card := congrArg card (inter_comm D (star g v))
      _ = ∑ e ∈ star g v, (if e ∈ D then 1 else 0 : ℕ) := by simp
      _ = ∑ e ∈ star g v, ∑ b, if e ∈ Z b then 1 else 0 := by
        apply sum_congr rfl
        intro e hes
        exact (he e hes).symm
  have ht := covered_of_balance (hbal v) hmean true
  have hf := covered_of_balance (hbal v) hmean false
  rw [hother] at hf
  exact ⟨ht, hf⟩

#print axioms balance_preserving_parity

/-- A loopless graph with cut size at least three has balanced spanning even rows. -/
theorem spanning_even_rows (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (hn : Nontrivial V) :
    ∃ q : ℕ, 0 < q ∧ ∃ A : Fin (3 * q) → Finset E,
      (∀ i, EvenState g (A i)) ∧
      (∀ i v, (A i ∩ star g v).Nonempty) ∧
      ∀ e, (∑ i, if e ∈ A i then 1 else 0 : ℕ) = q * 2 := by
  letI : Nontrivial V := hn
  obtain ⟨q, hq, D, hD, hfreq⟩ :=
    parity_counts hl hc ∅ (by simp) (fun _ => 2) (by simp)
  have heven : ∀ i, EvenState g (D i) := by
    intro i f
    simpa using hD i f
  obtain ⟨Z, hZ, hcount, hbal⟩ := balance_rows hl heven
  have hstar (v : V) : 3 ≤ (star g v).card := by
    obtain ⟨u, hu⟩ := exists_ne v
    have hcut := hc (fun x => decide (x = v)) ⟨u, v, by simp [hu]⟩
    rw [star, card_filter]
    exact hcut.trans_eq (sum_congr rfl fun e _ => by simp [jump])
  have hmean (v : V) :
      2 * Fintype.card (Fin (3 * q)) ≤ ∑ i, (Z i ∩ star g v).card := by
    rw [sum_inter_counts]
    have hs : ∀ e ∈ star g v,
        (∑ i, if e ∈ Z i then 1 else 0 : ℕ) = q * 2 := by
      intro e _
      rw [hcount e, hfreq e]
    rw [sum_congr rfl hs, sum_const]
    simp only [Fintype.card_fin, nsmul_eq_mul]
    have hv := hstar v
    calc
      2 * (3 * q) = 3 * (2 * q) := by ring
      _ ≤ (star g v).card * (2 * q) := Nat.mul_le_mul_right (2 * q) hv
      _ = (star g v).card * (q * 2) := by ring
  refine ⟨q, hq, Z, hZ, fun i v => covered_of_balance (hbal v) (hmean v) i, ?_⟩
  intro e
  rw [hcount e, hfreq e]

#print axioms spanning_even_rows

end
end RailBridge.Paired
