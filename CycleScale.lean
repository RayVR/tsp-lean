import JointRankLaw

/-!
# Cycle distribution scale

An empty state keeps the mean vertex weight at most `2 / 3`.
-/

namespace RailBridge

open Finset

theorem cycle_scale {n : ℕ} (hn : 4 ≤ n)
    (m : ℝ) (hm : 2 * (n : ℝ) / 3 ≤ m) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * m + 2 * (1 - t) = 2 * n / 3 ∧
      t * (m / n) ≤ 2 / 3 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hden : 0 < m - 2 := by linarith
  let t : ℝ := (2 * (n : ℝ) / 3 - 2) / (m - 2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
  have heq : t * m + 2 * (1 - t) = 2 * n / 3 := by
    calc
      t * m + 2 * (1 - t) = t * (m - 2) + 2 := by ring
      _ = (2 * (n : ℝ) / 3 - 2) + 2 := by rw [div_mul_cancel₀ _ hden.ne']
      _ = 2 * n / 3 := by ring
  have hratio : t * (m / n) ≤ 2 / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]
    linarith
  exact ⟨t, ht0, ht1, heq, hratio⟩

theorem cycle_extend {R V E : Type} [Fintype R] [Fintype V] [DecidableEq V] [DecidableEq E]
    (U : R → Finset V) (T : R → Finset E)
    (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hU : ∀ s, (U s).Nonempty) (hn : 4 ≤ Fintype.card V)
    (m : ℝ) (hm : 2 * (Fintype.card V : ℝ) / 3 ≤ m)
    (hmean : ∑ s, p s * ((U s).card : ℝ) = m)
    (hv : ∀ i, (∑ s, if i ∈ U s then p s else 0) ≤ m / Fintype.card V)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (he : ∀ e, (∑ s, if e ∈ T s then p s else 0) ≤ 2 * (m / Fintype.card V) * a e) :
    ∃ w : Option R → ℝ,
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
      (∀ i, (∑ s, if i ∈ Option.elim s ∅ U then w s else 0) ≤ 2 / 3) ∧
      ((∑ s, w s * ((Option.elim s ∅ U).card : ℝ)) +
        2 * (∑ s, if Option.elim s ∅ U = ∅ then w s else 0) = (2 / 3) * Fintype.card V) ∧
      (∀ i, (∑ s, if i ∈ Option.elim s ∅ T then w s else 0) ≤ (4 / 3) * a i) := by
  obtain ⟨t, ht0, ht1, hbal, hrat⟩ := cycle_scale hn m hm
  let w : Option R → ℝ := fun s => Option.elim s (1 - t) (fun r => t * p r)
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | r)
    · simpa [w] using sub_nonneg.2 ht1
    · exact mul_nonneg ht0 (hp r)
  · rw [Fintype.sum_option]
    simp only [w, Option.elim, ← mul_sum, hp1, mul_one]
    ring
  · intro i
    rw [Fintype.sum_option]
    simp only [w, Option.elim, not_mem_empty, ↓reduceIte, zero_add]
    have hpull : (∑ r, if i ∈ U r then t * p r else 0) = t * ∑ r, if i ∈ U r then p r else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hpull]
    calc
      t * (∑ r, if i ∈ U r then p r else 0) ≤ t * (m / Fintype.card V) :=
        mul_le_mul_of_nonneg_left (hv i) ht0
      _ ≤ 2 / 3 := hrat
  · rw [Fintype.sum_option, Fintype.sum_option]
    simp only [w, Option.elim, card_empty, Nat.cast_zero, mul_zero, zero_add, ↓reduceIte]
    have hsum1 : (∑ r, t * p r * ((U r).card : ℝ)) = t * m := by
      rw [← hmean, mul_sum]
      refine sum_congr rfl fun r _ => by ring
    have hsum2 : (∑ r, if U r = ∅ then t * p r else 0) = 0 := by
      refine sum_eq_zero fun r _ => ?_
      simp [(hU r).ne_empty]
    rw [hsum1, hsum2, add_zero]
    linarith
  · intro i
    rw [Fintype.sum_option]
    simp only [w, Option.elim, not_mem_empty, ↓reduceIte, zero_add]
    have hpull : (∑ r, if i ∈ T r then t * p r else 0) = t * ∑ r, if i ∈ T r then p r else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hpull]
    calc
      t * (∑ r, if i ∈ T r then p r else 0) ≤ t * (2 * (m / Fintype.card V) * a i) :=
        mul_le_mul_of_nonneg_left (he i) ht0
      _ = 2 * (t * (m / Fintype.card V)) * a i := by ring
      _ ≤ 2 * (2 / 3) * a i := by nlinarith [ha i]
      _ = (4 / 3) * a i := by ring

#print axioms cycle_scale
#print axioms cycle_extend

end RailBridge
