import CycleMidpoint.ShoreLift

/-!
# Each proper midpoint removes four or more half edges
-/

namespace CycleMidpoint

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {a b x : V → V → ℝ}

/-- Half integrality for a feasible table. -/
def Half (x : V → V → ℝ) : Prop :=
  ∀ i j, x i j = 0 ∨ x i j = 1 / 2 ∨ x i j = 1

/-- Count each half edge in each direction. -/
def halves (x : V → V → ℝ) : Finset (V × V) :=
  univ.filter fun e => x e.1 e.2 = 1 / 2

private theorem opposite (ha : SubtourFeasible a) (hb : SubtourFeasible b)
    {i j : V} (h : a i j < b i j) : ∃ k, b i k < a i k := by
  by_contra! hn
  have hs := sum_lt_sum (s := univ) (fun k _ => hn k) ⟨j, mem_univ _, h⟩
  rw [ha.row_sum, hb.row_sum] at hs
  exact (lt_irrefl _ hs)

private theorem four_increases (ha : SubtourFeasible a) (hb : SubtourFeasible b)
    (hne : a ≠ b) : 4 ≤ (univ.filter fun e : V × V => a e.1 e.2 < b e.1 e.2).card := by
  have hex : ∃ i j, a i j < b i j := by
    by_contra! hn
    apply hne
    funext i j
    refine le_antisymm (not_lt.mp ?_) (hn i j)
    intro h
    obtain ⟨k, hk⟩ := opposite hb ha h
    exact not_le_of_gt hk (hn i k)
  obtain ⟨i, j, h⟩ := hex
  obtain ⟨k, hk⟩ := opposite ha hb h
  obtain ⟨l, hl⟩ := opposite hb ha (i := k) (j := i) (by rw [hb.symm, ha.symm]; exact hk)
  have hij : i ≠ j := by rintro rfl; simp [ha.diag_zero, hb.diag_zero] at h
  have hki : k ≠ i := by rintro rfl; simp [ha.diag_zero, hb.diag_zero] at hk
  have hkj : k ≠ j := by rintro rfl; exact not_le_of_gt hk h.le
  have hkl : k ≠ l := by rintro rfl; simp [ha.diag_zero, hb.diag_zero] at hl
  let D : Finset (V × V) := {(i, j), (j, i), (k, l), (l, k)}
  have hc : D.card = 4 := by
    simp [D, hij, hij.symm, hki.symm, hkj.symm, hkl]
  rw [← hc]
  apply card_le_card
  intro e he
  simp only [D, mem_insert, mem_singleton] at he
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases he with rfl | rfl | rfl | rfl
  · exact h
  · change a j i < b j i
    rw [ha.symm, hb.symm]
    exact h
  · exact hl
  · change a l k < b l k
    rw [ha.symm, hb.symm]
    exact hl

/-- Each proper half-integral split removes eight or more ordered half edges. -/
theorem halves_drop (ha : SubtourFeasible a) (hb : SubtourFeasible b)
    (ha' : Half a) (hb' : Half b) (hx' : Half x)
    (hmean : ∀ i j, a i j + b i j = 2 * x i j) (hne : a ≠ b) :
    (halves a).card + 8 ≤ (halves x).card := by
  classical
  let I := univ.filter fun e : V × V => a e.1 e.2 < b e.1 e.2
  let J := univ.filter fun e : V × V => b e.1 e.2 < a e.1 e.2
  have hI : 4 ≤ I.card := four_increases ha hb hne
  have hJ : 4 ≤ J.card := four_increases hb ha hne.symm
  have d : Disjoint I J := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h).2.asymm (mem_filter.mp h').2
  have heq (i j : V) : x i j = 1 / 2 ↔ a i j = 1 / 2 ∨ a i j ≠ b i j := by
    have h := hmean i j
    rcases hx' i j with h₁ | h₁ | h₁ <;>
      rcases ha' i j with h₂ | h₂ | h₂ <;>
      rcases hb' i j with h₃ | h₃ | h₃ <;> norm_num [h₁, h₂, h₃] at *
  have hcover : halves x = halves a ∪ (I ∪ J) := by
    ext ⟨i, j⟩
    simp only [halves, I, J, mem_union, mem_filter, mem_univ, true_and,
      heq, ne_iff_lt_or_gt]
  have hd : Disjoint (halves a) (I ∪ J) := by
    apply disjoint_left.mpr
    rintro ⟨i, j⟩ h h'
    have haij : a i j = 1 / 2 := (mem_filter.mp h).2
    have hxij := (heq i j).mpr (.inl haij)
    have hab : a i j = b i j := by linarith [hmean i j]
    simp [I, J, hab] at h'
  rw [hcover, card_union_of_disjoint hd, card_union_of_disjoint d]
  omega

theorem halves_card_le (hx : SubtourFeasible x) :
    (halves x).card ≤ 4 * Fintype.card V := by
  classical
  have hs : (∑ e ∈ halves x, (1 / 2 : ℝ)) ≤ (∑ e : V × V, x e.1 e.2) := by
    refine le_trans (b := ∑ e ∈ halves x, x e.1 e.2) ?_ ?_
    · exact (sum_congr rfl fun e h => (mem_filter.mp h).2.symm).le
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hx.nonneg _ _
  rw [sum_const, nsmul_eq_mul, Fintype.sum_prod_type] at hs
  simp only [hx.row_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  have h : ((halves x).card : ℝ) ≤ 4 * Fintype.card V := by linarith
  exact_mod_cast h

#print axioms halves_drop
#print axioms halves_card_le

end

end CycleMidpoint
