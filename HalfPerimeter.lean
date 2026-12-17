import HalfCuts

/-!
# Perimeter bounds for half cuts
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [DecidableEq V]

/-- The penalty on the three edges of a triangle. -/
def perimeter (L : List (Finset V)) (h : V → ℕ) (b : ℕ) (v a d : V) : ℝ :=
  penalty L h b v a + penalty L h b v d + penalty L h b a d

private def majorBit (S : Finset V) (v a d : V) : ℕ :=
  if (v ∈ S ∧ a ∈ S) ∨ (v ∈ S ∧ d ∈ S) ∨ (a ∈ S ∧ d ∈ S) then 1 else 0

private theorem major_eq (S : Finset V) (v a d : V) :
    major S v a d = (majorBit S v a d : ℝ) := by
  unfold major majorBit
  split <;> norm_num

private theorem majorBit_le (S : Finset V) (v a d : V) : majorBit S v a d ≤ 1 := by
  unfold majorBit
  split <;> omega

private theorem inside_parity (S : Finset V) (v a d : V) :
    (inside S v a + inside S v d + inside S a d) % 2 =
      majorBit S v a d := by
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hd : d ∈ S <;>
    simp [inside, majorBit, hv, ha, hd]

private theorem empty_mod (h : V → ℕ) (b : ℕ) (v a d : V) :
    ((coeff [] h b v a % 2) + (coeff [] h b v d % 2) +
      (coeff [] h b a d % 2)) % 2 = b % 2 := by
  simp only [coeff, List.map_nil, List.sum_nil, add_zero]
  omega

private theorem single_mod (S : Finset V) (h : V → ℕ) (b : ℕ) (v a d : V) :
    ((coeff [S] h b v a % 2) + (coeff [S] h b v d % 2) +
      (coeff [S] h b a d % 2)) % 2 = (b + majorBit S v a d) % 2 := by
  have hs := inside_parity S v a d
  simp only [coeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

private theorem pair_mod (S T : Finset V) (h : V → ℕ) (b : ℕ) (v a d : V) :
    ((coeff [S, T] h b v a % 2) + (coeff [S, T] h b v d % 2) +
      (coeff [S, T] h b a d % 2)) % 2 =
      (b + majorBit S v a d + majorBit T v a d) % 2 := by
  have hs := inside_parity S v a d
  have ht := inside_parity T v a d
  simp only [coeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- An odd global coefficient gives a positive empty perimeter. -/
theorem empty_perimeter (h : V → ℕ) (b : ℕ) (hb : Odd b) (v a d : V) :
    1 ≤ perimeter [] h b v a d := by
  have hbmod := Nat.odd_iff.mp hb
  have hp := empty_mod h b v a d
  unfold perimeter penalty
  norm_cast
  omega

/-- One cut gives its required majority-side perimeter. -/
theorem single_perimeter (S : Finset V) (h : V → ℕ) (b : ℕ) (v a d : V) :
    (if Odd b then 1 - major S v a d else major S v a d) ≤
      perimeter [S] h b v a d := by
  classical
  let q := coeff [S] h b v a % 2 + coeff [S] h b v d % 2 +
    coeff [S] h b a d % 2
  let m := majorBit S v a d
  have hm : m ≤ 1 := majorBit_le S v a d
  have hq : q % 2 = (b + m) % 2 := single_mod S h b v a d
  have hper : perimeter [S] h b v a d = (q : ℝ) := by
    simp [perimeter, penalty, q]
  rw [major_eq, hper]
  change (if Odd b then 1 - (m : ℝ) else (m : ℝ)) ≤ (q : ℝ)
  by_cases hb : Odd b
  · have hbmod := Nat.odd_iff.mp hb
    rw [if_pos hb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
    · rw [hm0]
      norm_num
      exact_mod_cast (show 1 ≤ q by omega)
    · rw [hm1]
      norm_num
  · have hbmod := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hb)
    rw [if_neg hb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
    · rw [hm0]
      norm_num
    · rw [hm1]
      norm_num
      exact_mod_cast (show 1 ≤ q by omega)

/-- Two cuts give the difference of their required majority sides. -/
theorem pair_perimeter (S T : Finset V) (h : V → ℕ) (b : ℕ) (v a d : V) :
    |major S v a d - (if Odd b then 1 - major T v a d else major T v a d)| ≤
      perimeter [S, T] h b v a d := by
  classical
  let q := coeff [S, T] h b v a % 2 + coeff [S, T] h b v d % 2 +
    coeff [S, T] h b a d % 2
  let m := majorBit S v a d
  let n := majorBit T v a d
  have hm : m ≤ 1 := majorBit_le S v a d
  have hn : n ≤ 1 := majorBit_le T v a d
  have hq : q % 2 = (b + m + n) % 2 := pair_mod S T h b v a d
  have hper : perimeter [S, T] h b v a d = (q : ℝ) := by
    simp [perimeter, penalty, q]
  rw [major_eq, major_eq, hper]
  change |(m : ℝ) - (if Odd b then 1 - (n : ℝ) else (n : ℝ))| ≤ (q : ℝ)
  by_cases hb : Odd b
  · have hbmod := Nat.odd_iff.mp hb
    rw [if_pos hb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hn0 | hn1
    · rw [hm0, hn0]
      norm_num
      exact_mod_cast (show 1 ≤ q by omega)
    · rw [hm0, hn1]
      norm_num
    · rw [hm1, hn0]
      norm_num
    · rw [hm1, hn1]
      norm_num
      exact_mod_cast (show 1 ≤ q by omega)
  · have hbmod := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hb)
    rw [if_neg hb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hn0 | hn1
    · rw [hm0, hn0]
      norm_num
    · rw [hm0, hn1]
      norm_num
      exact_mod_cast (show 1 ≤ q by omega)
    · rw [hm1, hn0]
      norm_num
      exact_mod_cast (show 1 ≤ q by omega)
    · rw [hm1, hn1]
      norm_num

#print axioms empty_perimeter
#print axioms single_perimeter
#print axioms pair_perimeter

end

end HalfCuts
