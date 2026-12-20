import FourPort
import JoinMass

/-!
# Positive-weight selection on split states

The mass test excludes pairs that have the same partition of the four ports.
A positive-weight pair gives a cost that is equal to or less than the sum of the two expected
prices.
-/

namespace RailBridge.TwoPort
open Finset

abbrev Split := Option (Fin 3)

private lemma exists_pos_le {α : Type*} [Fintype α]
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    ∃ x, 0 < w x ∧ f x ≤ ∑ y, w y * f y := by
  by_contra h
  push_neg at h
  have hpos : ∃ x, 0 < w x := by
    by_contra h0
    push_neg at h0
    have hz : ∑ x, w x = 0 := sum_eq_zero fun x _ => le_antisymm (h0 x) (hw x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hpos
  let B := ∑ y, w y * f y
  have hlt : ∑ x, w x * B < ∑ x, w x * f x :=
    sum_lt_sum
      (fun x _ => by
        rcases (hw x).eq_or_lt with hx | hx
        · simp [← hx]
        · exact mul_le_mul_of_nonneg_left (h x hx).le (hw x))
      ⟨x₀, mem_univ x₀, mul_lt_mul_of_pos_left (h x₀ hx₀) hx₀⟩
  rw [← sum_mul, hsum, one_mul] at hlt
  exact lt_irrefl B hlt

/-- Select two compatible states for at most the sum of the two expected prices. -/
theorem split_min (p q c d : Split → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (h : ∀ k, p (some k) + q (some k) ≤ 1) :
    ∃ i j, 0 < p i ∧ 0 < q j ∧ (∀ k, i = some k → j ≠ some k) ∧
      c i + d j ≤ (∑ i, p i * c i) + ∑ j, q j * d j := by
  let L : Split → Fin 3 → Prop := fun i k => i = some k
  have hL : ∀ i a b, L i a → L i b → a = b :=
    fun _ _ _ ha hb => Option.some.inj (ha.symm.trans hb)
  obtain ⟨w, hw, hrow, hcol, hcomp⟩ :=
    (RailBridge.Join.joint_iff L L hL hL p q hp hq hp1 hq1).mpr fun k => by
      simpa [L] using h k
  have hw1 : ∑ t : Split × Split, w t.1 t.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simpa [hrow] using hp1
  obtain ⟨⟨i, j⟩, hwij, hcost⟩ :=
    exists_pos_le (fun t : Split × Split => w t.1 t.2) (fun t => c t.1 + d t.2)
      (fun t => hw t.1 t.2) hw1
  have hpi : 0 < p i := lt_of_lt_of_le hwij <| by
    rw [← hrow i]
    exact single_le_sum (fun j' _ => hw i j') (mem_univ j)
  have hqj : 0 < q j := lt_of_lt_of_le hwij <| by
    rw [← hcol j]
    exact single_le_sum (fun i' _ => hw i' j) (mem_univ i)
  have hexp : (∑ t : Split × Split, w t.1 t.2 * (c t.1 + d t.2)) =
      (∑ i, p i * c i) + ∑ j, q j * d j := by
    simp_rw [mul_add, sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul, hrow i]
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, hcol j]
  exact ⟨i, j, hpi, hqj, hcomp i j hwij, hcost.trans_eq hexp⟩

/-- Some positive-weight state has cost at most the total allowance. -/
theorem average_cut (x : Fin 3 → ℝ) (t : ℝ) (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t)
    (htot : (∑ i, x i) + t = 1) (c : Fin 3 → ℝ) (d B : ℝ)
    (hc : (∑ i, x i * c i) + t * d ≤ B) :
    (∃ i, 0 < x i ∧ c i ≤ B) ∨ (0 < t ∧ d ≤ B) := by
  let w : Split → ℝ := Option.elim' t x
  let f : Split → ℝ := Option.elim' d c
  have hw : ∀ s, 0 ≤ w s := by
    rintro (_ | i)
    · exact ht
    · exact hx i
  have hsum : ∑ s, w s = 1 := by
    rw [Fintype.sum_option]
    change t + ∑ i, x i = 1
    linarith
  obtain ⟨s, hs, hle⟩ := exists_pos_le w f hw hsum
  have hB : ∑ y, w y * f y ≤ B := by
    rw [Fintype.sum_option]
    change t * d + ∑ i, x i * c i ≤ B
    linarith
  rcases s with _ | i
  · exact Or.inr ⟨hs, hle.trans hB⟩
  · exact Or.inl ⟨i, hs, hle.trans hB⟩

#print axioms split_min
#print axioms average_cut

end RailBridge.TwoPort
