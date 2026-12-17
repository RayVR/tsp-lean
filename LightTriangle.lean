import TripleRow
import TripleAverage

namespace FractionalCuts

open Finset CutObjectives
noncomputable section

theorem light_triangle {V : Type} [Fintype V] [DecidableEq V]
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (A : V → V → ℝ) (ha : ∀ a b, 0 ≤ A a b)
    (hn : 4 ≤ Fintype.card V)
    (hcost : 9 * objective A (used U) < 4 * (Fintype.card V : ℝ))
    (S : V → Finset V) (hs : ∀ a, a ∈ S a)
    (hl : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      A a b + A a c + A b c < 2 → b ∈ S a ∧ c ∈ S a) :
    ∃ a, 4 ≤ (S a).card ∧ 2 < tripleMass U (S a) ∧
      ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A a b + A a c + A b c < 2 := by
  let charge (a b c : V) := A a b + A a c + A b c
  let rowCharge (a : V) := ∑ b, ∑ c, charge a b c * U a b c
  let lowMass (a : V) := ∑ b, ∑ c, if charge a b c < 2 then U a b c else 0
  have hrepeat (v a b : V) (h : v = a ∨ v = b ∨ a = b) : U v a b = 0 := by
    rcases h with rfl | rfl | rfl
    · rw [hu.arms, hu.centers, hu.diag]
    · rw [hu.centers, hu.diag]
    · exact hu.diag _ _
  have hpayment : (∑ a, rowCharge a) = 6 * objective A (used U) := by
    simpa [rowCharge, charge] using hu.triangle_payment A
  obtain ⟨a, harow⟩ : ∃ a, rowCharge a < 8 / 3 := by
    by_contra h
    push_neg at h
    have hsum : (∑ _a : V, (8 / 3 : ℝ)) ≤ ∑ a, rowCharge a :=
      sum_le_sum fun a _ => h a
    rw [hpayment] at hsum
    simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
    nlinarith
  have hdegree : (∑ b, ∑ c, U a b c) = 2 := by
    simpa [used] using hu.degree a
  have hpoint (b c : V) :
      2 * U a b c ≤ charge a b c * U a b c +
        2 * (if charge a b c < 2 then U a b c else 0) := by
    by_cases hlow : charge a b c < 2
    · simp only [hlow, if_true]
      have hc : 0 ≤ charge a b c := by
        dsimp only [charge]
        exact add_nonneg (add_nonneg (ha a b) (ha a c)) (ha b c)
      nlinarith [hu.nonneg a b c]
    · simp only [hlow, if_false, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hlow) (hu.nonneg a b c)
  have hmass_bound : 2 * (∑ b, ∑ c, U a b c) ≤
      rowCharge a + 2 * lowMass a := by
    calc
      2 * (∑ b, ∑ c, U a b c) = ∑ b, ∑ c, 2 * U a b c := by
        simp_rw [mul_sum]
      _ ≤ ∑ b, ∑ c, (charge a b c * U a b c +
          2 * (if charge a b c < 2 then U a b c else 0)) :=
        sum_le_sum fun b _ => sum_le_sum fun c _ => hpoint b c
      _ = rowCharge a + 2 * lowMass a := by
        simp only [sum_add_distrib, ← mul_sum, rowCharge, lowMass]
  have hlow : 2 / 3 < lowMass a := by
    rw [hdegree] at hmass_bound
    nlinarith
  have hex : ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ charge a b c < 2 := by
    by_contra h
    push_neg at h
    have hzero : lowMass a = 0 := by
      unfold lowMass
      apply sum_eq_zero
      intro b hb
      apply sum_eq_zero
      intro c hc
      by_cases hab : a = b
      · simp [hrepeat a b c (Or.inl hab)]
      by_cases hac : a = c
      · simp [hrepeat a b c (Or.inr (Or.inl hac))]
      by_cases hbc : b = c
      · simp [hrepeat a b c (Or.inr (Or.inr hbc))]
      by_cases hlight : charge a b c < 2
      · exact (not_lt_of_ge (h b c hab hac hbc) hlight).elim
      · simp [hlight]
    linarith
  obtain ⟨b, c, hab, hac, hbc, hlight⟩ := hex
  have hmembers : b ∈ S a ∧ c ∈ S a := hl a b c hab hac hbc (by simpa [charge] using hlight)
  have hsupport (d e : V) (hd : d ∉ S a ∨ e ∉ S a) :
      (if charge a d e < 2 then U a d e else 0) = 0 := by
    by_cases had : a = d
    · simp [hrepeat a d e (Or.inl had)]
    by_cases hae : a = e
    · simp [hrepeat a d e (Or.inr (Or.inl hae))]
    by_cases hde : d = e
    · simp [hrepeat a d e (Or.inr (Or.inr hde))]
    by_cases hlight' : charge a d e < 2
    · have hm := hl a d e had hae hde (by simpa [charge] using hlight')
      exact (hd.elim (fun h => h hm.1) (fun h => h hm.2)).elim
    · simp [hlight']
  have hrestrict : lowMass a =
      ∑ d ∈ S a, ∑ e ∈ S a, if charge a d e < 2 then U a d e else 0 := by
    unfold lowMass
    symm
    calc
      (∑ d ∈ S a, ∑ e ∈ S a, if charge a d e < 2 then U a d e else 0) =
          ∑ d ∈ S a, ∑ e ∈ univ, if charge a d e < 2 then U a d e else 0 := by
        apply sum_congr rfl
        intro d hd
        apply sum_subset (subset_univ (S a))
        intro e he hes
        exact hsupport d e (Or.inr hes)
      _ = ∑ d ∈ univ, ∑ e ∈ univ,
          if charge a d e < 2 then U a d e else 0 := by
        apply sum_subset (subset_univ (S a))
        intro d hd hds
        apply sum_eq_zero
        intro e he
        exact hsupport d e (Or.inl hds)
      _ = ∑ d, ∑ e, if charge a d e < 2 then U a d e else 0 := by simp
  have hrow_le : lowMass a ≤ ∑ d ∈ S a, ∑ e ∈ S a, U a d e := by
    rw [hrestrict]
    exact sum_le_sum fun d _ => sum_le_sum fun e _ => by
      split_ifs
      · exact le_rfl
      · exact hu.nonneg a d e
  have htriple : 2 < tripleMass U (S a) := by
    have hthree := three_row_le_tripleMass hu.nonneg hu.arms hu.centers hu.diag (S a) (hs a)
    nlinarith
  have hcard3 : 3 ≤ (S a).card := by
    have hsub : ({a, b, c} : Finset V) ⊆ S a := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxa | hxb | hxc
      · subst x
        exact hs a
      · subst x
        exact hmembers.1
      · subst x
        exact hmembers.2
    have heq : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
    rw [← heq]
    exact card_le_card hsub
  have hcard4 : 4 ≤ (S a).card := by
    by_cases h4 : 4 ≤ (S a).card
    · exact h4
    exfalso
    have hle : (S a).card < 4 := Nat.lt_of_not_ge h4
    have heq : (S a).card = 3 := by omega
    by_cases hall : S a = univ
    · have := hn
      rw [← card_univ, ← hall, heq] at this
      omega
    · have hsparse := hu.sparse (S a) (by omega) hall
      rw [heq] at hsparse
      norm_num at hsparse
      linarith
  exact ⟨a, hcard4, htriple, b, c, hab, hac, hbc, by simpa [charge] using hlight⟩

#print axioms light_triangle

end
end FractionalCuts
