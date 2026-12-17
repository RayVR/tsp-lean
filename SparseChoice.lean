import Mathlib.Tactic
import Mathlib.Data.Complex.ExponentialBounds

/-!
# The union bound for three independent ports

For a fixed number of equations, count their choices and the choices of a small set of neighbors.
The fourth power removes the floor in the exponent.
-/

namespace XorExpansion

private theorem choose_upper (N k : ℕ) (hk : 0 < k) :
    (Nat.choose N k : ℝ) ≤ (3 * (N : ℝ) / k)^k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hexp : (k:ℝ)^k / k.factorial ≤ 3^k := by
    apply (Real.pow_div_factorial_le_exp _ hk'.le k).trans
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  calc
    _ ≤ (N:ℝ)^k / k.factorial := Nat.choose_le_pow_div k N
    _ = ((N:ℝ)/k)^k * ((k:ℝ)^k / k.factorial) := by rw [div_pow]; field_simp
    _ ≤ ((N:ℝ)/k)^k * 3^k := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- The union bound for sets of size `s` is at most `(1/4)^s`. -/
theorem sparse_choice {n s : ℕ} (hs : 0 < s) (hsmall : 2^65*s ≤ n) :
    (Nat.choose (16*n) s:ℝ) * (Nat.choose (3*n) (7*s/4):ℝ) *
      (((7*s/4 : ℕ):ℝ) / n)^(3*s) ≤ (1/4:ℝ)^s := by
  let t := 7*s/4
  have ht : s ≤ t := by dsimp [t]; omega
  have ht' : 4*t ≤ 7*s := by dsimp [t]; omega
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  let a := (n:ℝ)/s
  have ha : (2:ℝ)^65 ≤ a := (le_div_iff₀ hs').mpr (by exact_mod_cast hsmall)
  have hapos : 0 < a := by unfold a; positivity
  have h₁ : (Nat.choose (16*n) s : ℝ) ≤ (48*a)^s := by
    refine (choose_upper _ s hs).trans_eq ?_
    dsimp [a]
    push_cast
    ring
  have h₂ : (Nat.choose (3*n) t : ℝ) ≤ (9*a)^t := by
    refine (choose_upper _ t (hs.trans_le ht)).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    calc
      _ ≤ 3*(((3*n:ℕ):ℝ))/s := div_le_div_of_nonneg_left (by positivity) hs' (by exact_mod_cast ht)
      _ = 9*a := by dsimp [a]; push_cast; ring
  have h₃ : (t:ℝ)/n ≤ 2/a := by
    calc
      _ ≤ 2*(s:ℝ)/n := by gcongr; exact_mod_cast (show t ≤ 2*s by omega)
      _ = 2/a := by unfold a; field_simp
  have h₄ : (48*a)^4 * (9*a)^7 * (2/a)^12 ≤ (1/4:ℝ)^4 := by
    calc
      _ = 48^4 * 9^7 * 2^12 / a := by field_simp; ring
      _ ≤ (1/4:ℝ)^4 := by rw [div_le_iff₀ hapos]; linarith only [ha]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ ((48*a)^s * (9*a)^t * (2/a)^(3*s))^4 := by
      change ((Nat.choose (16*n) s : ℝ) * (Nat.choose (3*n) t : ℝ) * ((t:ℝ)/n)^(3*s))^4 ≤ _
      gcongr
    _ = (48*a)^(4*s) * (9*a)^(4*t) * (2/a)^(12*s) := by ring
    _ ≤ (48*a)^(4*s) * (9*a)^(7*s) * (2/a)^(12*s) := by
      have : 1 ≤ 9*a := by linarith only [ha]
      gcongr
      exact this
    _ = ((48*a)^4 * (9*a)^7 * (2/a)^12)^s := by simp only [pow_mul,mul_pow]
    _ ≤ ((1/4:ℝ)^4)^s := pow_le_pow_left₀ (by positivity) h₄ _
    _ = _ := by rw [← pow_mul, mul_comm 4, pow_mul]

#print axioms sparse_choice

end XorExpansion
