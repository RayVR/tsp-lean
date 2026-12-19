import CyclePairSamples

/-!
# Reordered child boundary laws

The ends of the exceptional diagonal are on different sides of the split.
-/

namespace CutParityLaw.Cycle

open Finset

noncomputable section

private theorem exists_reordered (ρ : Equiv.Perm (Fin 4)) (p : Pattern) :
    ∃ q : Pattern, ∀ j, parity q (ρ j) = parity p j := by
  revert ρ p
  decide

/-- An even pattern in the new order of the four ports. -/
def reorderPattern (ρ : Equiv.Perm (Fin 4)) (p : Pattern) : Pattern :=
  Classical.choose (exists_reordered ρ p)

theorem reorderPattern_parity (ρ : Equiv.Perm (Fin 4)) (p : Pattern) (j : Fin 4) :
    parity (reorderPattern ρ p) (ρ j) = parity p j :=
  Classical.choose_spec (exists_reordered ρ p) j

theorem sample_bitMass {Ω : Type} [Fintype Ω]
    {μ : Ω → ℝ} {r : Ω → Pattern} {w : Fin 4 → Bool → ℝ}
    (hw : Projects μ r w) (a : Fin 4) :
    (∑ x, if parity (r x) a then μ x else 0) = bitMass w a := by
  classical
  calc
    _ = ∑ x, ∑ p : Pattern,
        if r x = p then (if parity p a then μ x else 0) else 0 := by
      simp
    _ = ∑ p : Pattern, if parity p a then w p.1 p.2 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      rintro ⟨s, b⟩ _
      by_cases h : parity (s, b) a
      · simpa only [h, ↓reduceIte] using hw s b
      simp [h]
    _ = bitMass w a := by rw [Fintype.sum_prod_type]; rfl

private theorem distribution_of_projects {Ω : Type} [Fintype Ω]
    {μ : Ω → ℝ} {r : Ω → Pattern} {w : Fin 4 → Bool → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) (hw : Projects μ r w) :
    Distribution w := by
  constructor
  · intro s b
    rw [← hw s b]
    exact sum_nonneg fun x _ => by
      split
      · exact hμ x
      · exact le_rfl
  · unfold stateMass
    calc
      _ = ∑ s, ∑ b, ∑ x, if r x = (s, b) then μ x else 0 := by
        apply sum_congr rfl
        intro s _
        apply sum_congr rfl
        intro b _
        rw [hw s b]
      _ = ∑ x, ∑ s, ∑ b, if r x = (s, b) then μ x else 0 := by
        calc
          _ = ∑ s, ∑ x, ∑ b, if r x = (s, b) then μ x else 0 := by
            apply sum_congr rfl
            intro s _
            rw [sum_comm]
          _ = _ := by rw [sum_comm]
      _ = ∑ x, μ x := by
        apply sum_congr rfl
        intro x _
        rcases r x with ⟨s, b⟩
        fin_cases s <;> cases b <;> simp [Fin.sum_univ_four]
      _ = 1 := hsum

private theorem pair_total (k : Fin 3) : ∑ x, pairWeight k x = 1 := by
  simp [PairSample, pairWeight, Fintype.sum_prod_type, Fintype.sum_bool]

private theorem pair_nonneg (k : Fin 3) (x : PairSample) : 0 ≤ pairWeight k x := by
  unfold pairWeight
  norm_num

private theorem reordered_bitMass (k : Fin 3) (i : Fin 2) (ρ : Equiv.Perm (Fin 4))
    (w : Fin 4 → Bool → ℝ)
    (hw : Projects (pairWeight k) (fun x => reorderPattern ρ (pairChild k x i)) w)
    (a : Fin 4) : bitMass w a = bitMass (pairLaw k) (ρ.symm a) := by
  rw [← sample_bitMass hw, ← sample_bitMass (pair_child k i)]
  apply sum_congr rfl
  intro x _
  have h := reorderPattern_parity ρ (pairChild k x i) (ρ.symm a)
  simp at h
  rw [h]

private theorem reordered_xor (k : Fin 3) (i : Fin 2) (ρ : Equiv.Perm (Fin 4))
    (w : Fin 4 → Bool → ℝ)
    (hw : Projects (pairWeight k) (fun x => reorderPattern ρ (pairChild k x i)) w)
    (a b : Fin 4) :
    xorMass w a b = xorMass (pairLaw k) (ρ.symm a) (ρ.symm b) := by
  rw [← hw.difference_eq, ← (pair_child k i).difference_eq]
  unfold difference
  apply sum_congr rfl
  intro x _
  have ha := reorderPattern_parity ρ (pairChild k x i) (ρ.symm a)
  have hb := reorderPattern_parity ρ (pairChild k x i) (ρ.symm b)
  simp at ha hb
  simp [ha, hb]

private theorem pairLaw_xor_le (k : Fin 3) (a b : Fin 4) :
    xorMass (pairLaw k) a b ≤ 2 / 3 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [pairLaw, xorMass, corner, stateBit, baseBit, Fin.sum_univ_four,
      Fintype.sum_bool] <;> norm_num

private def badPair (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)

private theorem pairLaw_xor_eq (k : Fin 3) (a b : Fin 4)
    (hne : a ≠ b) (hbad : ¬ badPair a b) :
    xorMass (pairLaw k) a b = 2 / 3 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [badPair, pairLaw, xorMass, corner, stateBit, baseBit, Fin.sum_univ_four,
      Fintype.sum_bool] at hne hbad ⊢ <;> norm_num

set_option maxHeartbeats 1000000 in
private theorem first_not_bad (ρ : Equiv.Perm (Fin 4))
    (h : (ρ 0 = 0 ∨ ρ 0 = 1) ↔ ¬ (ρ 3 = 0 ∨ ρ 3 = 1)) :
    ¬ badPair (ρ.symm 0) (ρ.symm 1) := by
  have heq {a b : Fin 4} (hab : ρ.symm a = b) : ρ b = a := by
    rw [← hab]
    simp
  have hother :
      (ρ 1 = 0 ∨ ρ 1 = 1) ↔ ¬ (ρ 2 = 0 ∨ ρ 2 = 1) := by
    have h01 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
    have h02 : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
    have h03 : ρ 0 ≠ ρ 3 := ρ.injective.ne (by decide)
    have h12 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
    have h13 : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
    have h23 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
    generalize ha : ρ 0 = a at h h01 h02 h03
    generalize hb : ρ 1 = b at h01 h12 h13
    generalize hc : ρ 2 = c at h02 h12 h23
    generalize hd : ρ 3 = d at h h03 h13 h23
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  intro hbad
  rcases hbad with hbad | hbad | hbad | hbad
  · have h0 := heq hbad.1
    have h3 := heq hbad.2
    simp [h0, h3] at h
  · have h3 := heq hbad.1
    have h0 := heq hbad.2
    simp [h0, h3] at h
  · have h1 := heq hbad.1
    have h2 := heq hbad.2
    simp [h1, h2] at hother
  · have h2 := heq hbad.1
    have h1 := heq hbad.2
    simp [h1, h2] at hother

/-- The new child law stays in the triangle if the exceptional diagonal crosses the split. -/
theorem pair_reorder (k : Fin 3) (i : Fin 2) (ρ : Equiv.Perm (Fin 4))
    (h : (ρ 0 = 0 ∨ ρ 0 = 1) ↔ ¬ (ρ 3 = 0 ∨ ρ 3 = 1)) :
    ∃ (t : PairSample → Pattern) (w : Fin 4 → Bool → ℝ),
      Projects (pairWeight k) t w ∧
      (Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3) ∧
      ∀ x j, parity (t x) (ρ j) = parity (pairChild k x i) j := by
  let t : PairSample → Pattern := fun x => reorderPattern ρ (pairChild k x i)
  let w : Fin 4 → Bool → ℝ := fun s b =>
    ∑ x, if t x = (s, b) then pairWeight k x else 0
  have hw : Projects (pairWeight k) t w := by
    intro s b
    rfl
  have hd : Distribution w :=
    distribution_of_projects (pair_nonneg k) (pair_total k) hw
  have hm (a : Fin 4) : bitMass w a = 1 / 2 := by
    rw [reordered_bitMass k i ρ w hw]
    exact ((feasibleRegion_iff_moments_of_complementary (pair_child_region k).1).mp
      (pair_child_region k).2.1).2.1 (ρ.symm a)
  have h01 : xorMass w 0 1 = 2 / 3 := by
    rw [reordered_xor k i ρ w hw]
    apply pairLaw_xor_eq
    · exact ρ.symm.injective.ne (by decide)
    · exact first_not_bad ρ h
  have h02 : xorMass w 0 2 ≤ 2 / 3 := by
    rw [reordered_xor k i ρ w hw]
    exact pairLaw_xor_le k _ _
  have h03 : xorMass w 0 3 ≤ 2 / 3 := by
    rw [reordered_xor k i ρ w hw]
    exact pairLaw_xor_le k _ _
  have hr := feasibleRegion_iff_moments.mpr ⟨hd, hm, h01, h02⟩
  refine ⟨t, w, hw, ⟨hr.1, hr.2, h03⟩, ?_⟩
  intro x j
  exact reorderPattern_parity ρ (pairChild k x i) j

#print axioms pair_reorder

end
end CutParityLaw.Cycle
