import MixedTerminals
import FourPeriods

/-!
# Residue patterns for denominator five

The terminal charges leave three arithmetic patterns when the gap is four.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V]
variable {U : V → V → V → ℝ}

/-- The sum of the leaf residues modulo five. -/
def fiveResidueMass (q : V → ℕ) : ℕ := ∑ i, q i % 5

/-- The number of nonzero leaf residues modulo five. -/
def fiveResidueCount (q : V → ℕ) : ℕ :=
  (univ.filter fun i => ¬5 ∣ q i).card

/-- The sum of the complementary nonzero leaf residues modulo five. -/
def fiveResidueCharge (q : V → ℕ) : ℕ :=
  ∑ i, residueCharge 5 (q i)

/-- Complementary residues and ordinary residues partition five units. -/
theorem five_residue_partition (q : V → ℕ) :
    fiveResidueCharge q + fiveResidueMass q = 5 * fiveResidueCount q := by
  have hpoint (i : V) :
      residueCharge 5 (q i) + q i % 5 = if ¬5 ∣ q i then 5 else 0 := by
    by_cases hi : 5 ∣ q i
    · have hz := Nat.dvd_iff_mod_eq_zero.mp hi
      simp [residueCharge, hi, hz]
    · have hp : 0 < q i % 5 := Nat.pos_of_ne_zero
          (fun hz => hi (Nat.dvd_iff_mod_eq_zero.mpr hz))
      simp [residueCharge, hi]
  rw [fiveResidueCharge, fiveResidueMass, ← sum_add_distrib]
  calc
    ∑ i, (residueCharge 5 (q i) + q i % 5) =
        ∑ i, if ¬5 ∣ q i then 5 else 0 := sum_congr rfl fun i _ => hpoint i
    _ = 5 * fiveResidueCount q := by
      rw [← sum_filter]
      simp [fiveResidueCount, mul_comm]

/-- Each nonzero residue is at most four. -/
theorem five_residue_mass_le (q : V → ℕ) :
    fiveResidueMass q ≤ 4 * fiveResidueCount q := by
  rw [fiveResidueMass]
  calc
    ∑ i, q i % 5 ≤ ∑ i, if ¬5 ∣ q i then 4 else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : 5 ∣ q i
      · simp [hi, Nat.dvd_iff_mod_eq_zero.mp hi]
      · have hlt := Nat.mod_lt (q i) (by decide : 0 < 5)
        simp [hi]
        omega
    _ = 4 * fiveResidueCount q := by
      rw [← sum_filter]
      simp [fiveResidueCount, mul_comm]

/-- The denominator-five budget leaves three residue patterns. -/
theorem five_residue_patterns (m R X ρ b : ℕ) (Z : ℝ)
    (hb : b ≤ 3) (hlarge : 26 ≤ m + R) (hdiv : 5 ∣ m + R + 4)
    (hresidue : ρ + R = 5 * X) (hR : R ≤ 4 * X)
    (hthreshold : R + 18 ≤ ρ + 3 * m)
    (hcharge : (3 * ρ + 10 * (3 - b) : ℕ) ≤ 4 * m + 6 * Z)
    (hdefect : (2 * b : ℕ) ≤ Z) (hbudget : Z + m < 12) :
    (m = 9 ∧ ρ = 8 ∧ X = 5 ∧ b = 1) ∨
      (m = 10 ∧ ρ = 4 ∧ X = 4 ∧ b = 0) ∨
        (m = 11 ∧ ρ = 5 ∧ (X = 4 ∨ X = 5) ∧ b = 0) := by
  obtain ⟨n, hn⟩ := hdiv
  push_cast at hdefect hcharge
  rw [Nat.cast_sub hb] at hcharge
  have hmbR : ((m + 2 * b : ℕ) : ℝ) < 12 := by
    push_cast
    linarith
  have hmb : m + 2 * b < 12 := by exact_mod_cast hmbR
  have hchargeR :
      (((3 * ρ + 10 * (3 - b) + 2 * m : ℕ) : ℝ)) < 72 := by
    push_cast
    rw [Nat.cast_sub hb]
    linarith
  have hchargeN : 3 * ρ + 10 * (3 - b) + 2 * m < 72 := by
    exact_mod_cast hchargeR
  have htb : 3 - b + b = 3 := Nat.sub_add_cancel hb
  have hρ : 44 ≤ ρ + 4 * m := by omega
  have hm : m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hm with rfl | rfl | rfl <;> omega

/-- A gap-four violation reduces to two external residue-count inequalities. -/
theorem five_residue_patterns_of_violation [DecidableEq V] (hu : TripleWeights U)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice 5 q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ 5 : ℕ) : ℝ))
    (hgap : 5 * ((L.card + ∑ i, q i) ⌈/⌉ 5) -
      (L.card + ∑ i, q i) = 4)
    {A B C : Finset V} {P : Multiset (Finset V)}
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hp : ∀ S ∈ P, large S) (hm : L.card = P.card + 3)
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum P i j)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A,
      lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B,
      lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
    (hc0 : ∀ i ∈ C, ∀ j ∈ C,
      lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
    (hlarge : 26 ≤ L.card + fiveResidueMass q)
    (hthreshold : fiveResidueMass q + 18 ≤ fiveResidueCharge q + 3 * L.card) :
    (L.card = 9 ∧ fiveResidueCharge q = 8 ∧ fiveResidueCount q = 5 ∧
        nonneutralTipCount 5 q A B C = 1) ∨
      (L.card = 10 ∧ fiveResidueCharge q = 4 ∧ fiveResidueCount q = 4 ∧
        nonneutralTipCount 5 q A B C = 0) ∨
      (L.card = 11 ∧ fiveResidueCharge q = 5 ∧
        (fiveResidueCount q = 4 ∨ fiveResidueCount q = 5) ∧
        nonneutralTipCount 5 q A B C = 0) := by
  let N := L.card + ∑ i, q i
  let M := N ⌈/⌉ 5
  let Q := ∑ i, q i / 5
  let Z := weigh U (triError 5 q (lengthSum L)) + totalSpare U L
  have hq : ∑ i, q i = fiveResidueMass q + 5 * Q := by
    rw [fiveResidueMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.mod_add_div (q i) 5).symm
  have hNle : N ≤ 5 * M := (ceilDiv_le_iff_le_mul (by decide : 0 < 5)).mp le_rfl
  have hNeq : N + 4 = 5 * M := by
    dsimp only [N, M] at hNle ⊢
    omega
  have hdiv : 5 ∣ L.card + fiveResidueMass q + 4 := by
    refine ⟨M - Q, ?_⟩
    dsimp only [N] at hNeq
    omega
  have hpart := five_residue_partition q
  have hmass := five_residue_mass_le q
  have hbudget₀ := triangle_budget hu (by decide : 0 < 5) q L he hbad
  have hbudget : Z + L.card < 12 := by
    dsimp only [Z]
    rw [hgap] at hbudget₀
    norm_num at hbudget₀ ⊢
    exact hbudget₀
  have hbcount : nonneutralTipCount 5 q A B C ≤ 3 := by
    unfold nonneutralTipCount
    split_ifs <;> omega
  have hcharge₀ := three_mixed_terminal_residue hu (by decide : 2 ≤ 5) q L he
    ha hb hc hab hac hbc hp hm hD
  have hcharge :
      ((3 * fiveResidueCharge q +
          10 * (3 - nonneutralTipCount 5 q A B C) : ℕ) : ℝ) ≤
        4 * L.card + 6 * Z := by
    have hsum : (∑ i, (residueCharge 5 (q i) : ℝ)) =
        (fiveResidueCharge q : ℝ) := by simp [fiveResidueCharge]
    rw [hsum] at hcharge₀
    norm_num at hcharge₀
    dsimp only [Z]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hbcount]
    norm_num
    exact hcharge₀
  have hdefect₀ := mixed_terminal_defect hu (by decide : 2 ≤ 5) q L he
    ha hb hc hab hac hbc hp hm hD ha0 hb0 hc0
  have hdefect : ((2 * nonneutralTipCount 5 q A B C : ℕ) : ℝ) ≤ Z := by
    dsimp only [Z]
    push_cast
    exact hdefect₀
  exact five_residue_patterns L.card (fiveResidueMass q) (fiveResidueCount q)
    (fiveResidueCharge q) (nonneutralTipCount 5 q A B C) Z hbcount hlarge hdiv hpart hmass
    hthreshold hcharge hdefect hbudget

#print axioms five_residue_partition
#print axioms five_residue_mass_le
#print axioms five_residue_patterns
#print axioms five_residue_patterns_of_violation

end

end HalfCuts
