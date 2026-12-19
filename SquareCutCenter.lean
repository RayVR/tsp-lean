import SquareLinear

/-!
# A cut bound at the center of a cube face

Each free coordinate with a nonzero price adds one or more to the minimum.
For a single such coordinate, the witness for its cheaper value gives the bound.
-/

namespace FundamentalMatch

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The center has value two or more if each free coordinate has witnesses at each end. -/
theorem cut_center (B : ℝ) (w a : I → ℝ)
    (hw : ∀ i, w i = 0 ∨ 2 ≤ |w i|)
    (ha : ∀ i, a i = 0 ∨ a i = 1/2 ∨ a i = 1)
    (hn : ∀ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1) → 0 ≤ B + ∑ i, b i * w i)
    (hex : ∃ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1) ∧
      (∀ i, a i ≠ 1/2 → b i = a i) ∧ 2 ≤ B + ∑ i, b i * w i)
    (hfix : ∀ j, a j = 1/2 → ∀ d : ℝ, (d = 0 ∨ d = 1) →
      ∃ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1) ∧
        (∀ i, a i ≠ 1/2 → b i = a i) ∧ b j = d ∧ 2 ≤ B + ∑ i, b i * w i) :
    2 ≤ B + ∑ i, a i * w i := by
  let b : I → ℝ := fun i => if a i = 1/2 then (if w i < 0 then 1 else 0) else a i
  have hb : ∀ i, b i = 0 ∨ b i = 1 := fun i => by
    by_cases h : a i = 1/2
    · by_cases hw0 : w i < 0 <;> simp [b, h, hw0]
    · rcases ha i with h0 | hhalf | h1
      · simp [b, h, h0]
      · exact absurd hhalf h
      · simp [b, h, h1]
  have hdiff : ∀ i, 0 ≤ (a i - b i) * w i := fun i => by
    by_cases h : a i = 1/2
    · by_cases hw0 : w i < 0 <;> simp only [b, h, hw0, ↓reduceIte] <;> nlinarith
    · simp only [b, h, ↓reduceIte, sub_self, zero_mul, le_refl]
  let S : Finset I := univ.filter fun i => a i = 1/2 ∧ w i ≠ 0
  match hS : S.card with
  | 0 =>
    obtain ⟨c, _, hcfix, hc⟩ := hex
    have heq : ∑ i, c i * w i = ∑ i, a i * w i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : a i = 1/2
      · by_cases hw0 : w i = 0
        · simp [hw0]
        · have hi : i ∈ S := mem_filter.mpr ⟨mem_univ i, h, hw0⟩
          simp [card_eq_zero.mp hS] at hi
      · rw [hcfix i h]
    linarith
  | 1 =>
    obtain ⟨j, hj⟩ := card_eq_one.mp hS
    have hjS : j ∈ S := by rw [hj]; exact mem_singleton_self j
    have haj : a j = 1/2 := (mem_filter.mp hjS).2.1
    obtain ⟨c, _, hcfix, hcj, hc⟩ := hfix j haj (b j) (hb j)
    have hle : ∑ i, c i * w i ≤ ∑ i, a i * w i := by
      refine sum_le_sum fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        rw [hcj]
        linarith [hdiff i]
      · by_cases h : a i = 1/2
        · by_cases hw0 : w i = 0
          · simp [hw0]
          · have hi : i ∈ S := mem_filter.mpr ⟨mem_univ i, h, hw0⟩
            rw [hj, mem_singleton] at hi
            exact absurd hi hij
        · rw [hcfix i h]
    linarith
  | n + 2 =>
    have hstep : ∀ i ∈ S, (1 : ℝ) ≤ (a i - b i) * w i := fun i hi => by
      obtain ⟨h, hw0⟩ := (mem_filter.mp hi).2
      have h2 : 2 ≤ |w i| := (hw i).resolve_left hw0
      by_cases hlt : w i < 0
      · simp only [b, h, hlt, ↓reduceIte]
        rw [abs_of_neg hlt] at h2
        linarith
      · simp only [b, h, hlt, ↓reduceIte]
        rw [abs_of_nonneg (not_lt.mp hlt)] at h2
        linarith
    have h1 : (S.card : ℝ) ≤ ∑ i ∈ S, (a i - b i) * w i := by
      simpa using sum_le_sum hstep
    have h2 : ∑ i ∈ S, (a i - b i) * w i ≤ ∑ i, (a i - b i) * w i :=
      sum_le_univ_sum_of_nonneg hdiff
    have h3 : (2 : ℝ) ≤ (S.card : ℝ) := by
      rw [hS]
      push_cast
      linarith
    have hsplit : ∑ i, (a i - b i) * w i = (∑ i, a i * w i) - ∑ i, b i * w i := by
      simp_rw [sub_mul, sum_sub_distrib]
    linarith [hn b hb]

#print axioms cut_center

end FundamentalMatch
