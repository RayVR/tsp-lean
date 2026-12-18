import TerminalBudget

/-!
# Small parity totals

Even denominators and a small odd-label budget give explicit residue bounds.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A gap of three makes a small parity total at most seven. -/
theorem parity_total_le_seven (q : V → ℕ) (k m : ℕ) (hk : Even k)
    (hgap : ∃ n, m + ∑ i, q i + 3 = k * n)
    (hsmall : (m : ℝ) + (∑ i, q i % 2 : ℕ) < 9) :
    m + ∑ i, q i % 2 ≤ 7 := by
  obtain ⟨n,hn⟩ := hgap
  have hpar := Nat.even_iff.mp (hk.mul_right n)
  rw [← hn] at hpar
  have hsum := Finset.sum_nat_mod univ 2 q
  have hlt : m + (∑ i, q i % 2) < 9 := by exact_mod_cast hsmall
  omega

private theorem residue_sum_bound (q : V → ℕ) (k : ℕ) (hk : Even k)
    (hkpos : 0 < k) :
    let X := Finset.univ.filter fun i ↦ Even (q i) ∧ ¬ k ∣ q i
    ∑ i, q i % k ≤
      (k - 1) * (∑ i, q i % 2) + (k - 2) * X.card := by
  intro X
  have hp : ∀ i : V,
      q i % k ≤ (k - 1) * (q i % 2) +
        (k - 2) * (if i ∈ X then 1 else 0) := by
    intro i
    by_cases hi : Even (q i)
    · rw [Nat.even_iff] at hi
      by_cases hki : k ∣ q i
      · have hz : q i % k = 0 := Nat.dvd_iff_mod_eq_zero.mp hki
        simp [X, hi, hki, hz]
      · have hqEven : Even (q i) := Nat.even_iff.mpr hi
        have hmem : i ∈ X := by simp [X, hqEven, hki]
        have hlt := Nat.mod_lt (q i) hkpos
        have hprodEven : Even (k * (q i / k)) := hk.mul_right _
        have hsumEven : Even (q i % k + k * (q i / k)) := by
          rw [Nat.mod_add_div]
          exact hqEven
        have hremEven : Even (q i % k) := (Nat.even_add.mp hsumEven).mpr hprodEven
        obtain ⟨u, hu⟩ := hremEven
        obtain ⟨s, hks⟩ := hk
        simp only [hmem, if_true, hi, Nat.mul_zero, zero_add, Nat.mul_one]
        omega
    · have hodd : q i % 2 = 1 := by
        rw [Nat.even_iff] at hi
        have := Nat.mod_two_eq_zero_or_one (q i)
        omega
      have hlt := Nat.mod_lt (q i) hkpos
      rw [hodd]
      omega
  calc
    ∑ i, q i % k ≤ ∑ i, ((k - 1) * (q i % 2) +
        (k - 2) * (if i ∈ X then 1 else 0)) := Finset.sum_le_sum fun i _ ↦ hp i
    _ = (k - 1) * (∑ i, q i % 2) + (k - 2) * X.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp

/-- The remaining small-denominator cases have residue total at most four denominators. -/
theorem small_parity_residue_bound (q : V → ℕ) (k m : ℕ)
    (hk4 : 4 ≤ k) (hkEven : Even k)
    (hkm : 2 + k ≤ m + 3)
    (hbudget : m + ∑ v, q v % 2 ≤ 7)
    (hcount :
      let X := Finset.univ.filter fun i ↦ Even (q i) ∧ ¬ k ∣ q i
      2 * X.card + ∑ v, q v % 2 ≤ m + 2 ∨
      m = 3 ∧ (∑ v, q v % 2) ≤ 3 ∧ 2 * X.card + ∑ v, q v % 2 ≤ 7) :
    m + ∑ v, q v % k ≤ 4 * k := by
  let X := Finset.univ.filter fun i ↦ Even (q i) ∧ ¬ k ∣ q i
  let O := ∑ v, q v % 2
  have hkpos : 0 < k := by omega
  have hres := residue_sum_bound q k hkEven hkpos
  change (∑ i, q i % k) ≤ (k - 1) * O + (k - 2) * X.card at hres
  change 2 * X.card + O ≤ m + 2 ∨ m = 3 ∧ O ≤ 3 ∧ 2 * X.card + O ≤ 7 at hcount
  change m + O ≤ 7 at hbudget
  obtain ⟨t, hkt⟩ := hkEven
  have hcases : k = 4 ∨ k = 6 ∨ k = 8 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

#print axioms parity_total_le_seven
#print axioms small_parity_residue_bound

end

end HalfCuts
