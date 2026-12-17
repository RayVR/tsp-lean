import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace PolynomialSquares

open Polynomial

private theorem nonnegative_factor_of_sq_mul {r : ℝ} {q : Polynomial ℝ}
    (h : ∀ x : ℝ, 0 ≤ (((X - C r) ^ 2) * q).eval x) :
    ∀ x : ℝ, 0 ≤ q.eval x := by
  have hoff : {r}ᶜ ⊆ {x : ℝ | 0 ≤ q.eval x} := by
    intro x hx
    have hmul := h x
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hmul
    exact nonneg_of_mul_nonneg_right hmul (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  have hclosed : IsClosed {x : ℝ | 0 ≤ q.eval x} :=
    isClosed_le continuous_const q.continuous
  have hclosure : closure ({r}ᶜ : Set ℝ) ⊆ {x : ℝ | 0 ≤ q.eval x} :=
    hclosed.closure_subset_iff.mpr hoff
  rw [(dense_compl_singleton r).closure_eq] at hclosure
  exact fun x => hclosure (Set.mem_univ x)

private theorem sq_factor_of_nonnegative_root {p : Polynomial ℝ} {r : ℝ}
    (hp0 : p ≠ 0) (hp : ∀ x : ℝ, 0 ≤ p.eval x) (hr : p.IsRoot r) :
    ∃ q : Polynomial ℝ, p = (X - C r) ^ 2 * q ∧ ∀ x : ℝ, 0 ≤ q.eval x := by
  have hmin : IsLocalMin (fun x : ℝ => p.eval x) r :=
    Filter.Eventually.of_forall fun x => by
      change p.eval r ≤ p.eval x
      rw [hr]
      exact hp x
  have hderiv : p.derivative.IsRoot r :=
    hmin.hasDerivAt_eq_zero (p.hasDerivAt r)
  have hmult : 1 < p.rootMultiplicity r :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨hr, hderiv⟩
  have hdvd : (X - C r) ^ 2 ∣ p :=
    dvd_trans (pow_dvd_pow (X - C r) hmult) (p.pow_rootMultiplicity_dvd r)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, hq, ?_⟩
  apply nonnegative_factor_of_sq_mul
  intro x
  rw [← hq]
  exact hp x

private theorem monic_quadratic_shape {f : Polynomial ℝ} (hf : f.Monic)
    (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  apply (Polynomial.ext_iff_natDegree_le hdeg.le (by compute_degree)).mpr
  intro i hi
  have hcoeff : f.coeff 2 = 1 := by
    rw [← hdeg]
    exact hf.coeff_natDegree
  interval_cases i <;> simp [hcoeff]

private theorem monic_quadratic_sq_add_sq {f : Polynomial ℝ} (hf : f.Monic)
    (hdeg : f.natDegree = 2) (hroot : ∀ x : ℝ, ¬f.IsRoot x) :
    ∃ a b : Polynomial ℝ,
      a.natDegree ≤ 1 ∧ b.natDegree ≤ 1 ∧ f = a ^ 2 + b ^ 2 ∧
        ∀ x : ℝ, 0 < f.eval x := by
  let B := f.coeff 1
  let D := f.coeff 0
  have hdisc : discrim (1 : ℝ) B D < 0 := by
    by_contra hn
    have hnonneg : 0 ≤ discrim (1 : ℝ) B D := le_of_not_gt hn
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := (1 : ℝ)) one_ne_zero
      ⟨√(discrim (1 : ℝ) B D), by simpa [pow_two] using (Real.sq_sqrt hnonneg).symm⟩
    apply hroot x
    rw [monic_quadratic_shape hf hdeg]
    simpa [B, D, pow_two] using hx
  have hradpos : 0 < D - (B / 2) ^ 2 := by
    simp only [discrim] at hdisc
    nlinarith
  have hfpos : ∀ x : ℝ, 0 < f.eval x := by
    intro x
    rw [monic_quadratic_shape hf hdeg]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    dsimp [B, D] at hradpos ⊢
    nlinarith [sq_nonneg (x + f.coeff 1 / 2)]
  let a : Polynomial ℝ := X + C (B / 2)
  let b : Polynomial ℝ := C √(D - (B / 2) ^ 2)
  refine ⟨a, b, by simp [a], by simp [b], ?_, hfpos⟩
  · rw [monic_quadratic_shape hf hdeg]
    dsimp [a, b, B, D]
    rw [show (C √(D - (B / 2) ^ 2)) ^ 2 = C (√(D - (B / 2) ^ 2) ^ 2) by simp]
    rw [Real.sq_sqrt hradpos.le]
    dsimp [B, D]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring

private theorem no_root_step {p : Polynomial ℝ} (hdegree : 0 < p.natDegree)
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) (hroot : ∀ x : ℝ, ¬p.IsRoot x) :
    ∃ q a b : Polynomial ℝ,
      p = (a ^ 2 + b ^ 2) * q ∧ a.natDegree ≤ 1 ∧ b.natDegree ≤ 1 ∧
        (∀ x : ℝ, 0 ≤ q.eval x) ∧ q.natDegree + 2 = p.natDegree := by
  obtain ⟨f, hfmonic, hfirr, hfp⟩ :=
    Polynomial.exists_monic_irreducible_factor p
      (Polynomial.not_isUnit_of_natDegree_pos p hdegree)
  have hfroot : ∀ x : ℝ, ¬f.IsRoot x := by
    intro x hfx
    apply hroot x
    obtain ⟨q, hq⟩ := hfp
    rw [hq]
    change (f * q).eval x = 0
    rw [eval_mul, mul_eq_zero]
    exact Or.inl hfx
  have hfdegpos : 0 < f.natDegree := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hone : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfmonic hzero
    rw [hone] at hfirr
    exact hfirr.not_isUnit isUnit_one
  have hfdeg : f.natDegree = 2 := by
    have hle := hfirr.natDegree_le_two
    have hneone : f.natDegree ≠ 1 := by
      intro hone
      apply hfroot (-f.coeff 0)
      rw [hfmonic.eq_X_add_C hone]
      simp
    omega
  obtain ⟨a, b, hadeg, hbdeg, hfsq, hfpos⟩ :=
    monic_quadratic_sq_add_sq hfmonic hfdeg hfroot
  obtain ⟨q, hpq⟩ := hfp
  have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdegree
  have hf0 : f ≠ 0 := hfirr.ne_zero
  have hq0 : q ≠ 0 := by
    intro hq
    apply hp0
    rw [hpq, hq, mul_zero]
  have hqnonneg : ∀ x : ℝ, 0 ≤ q.eval x := by
    intro x
    have hmul := hp x
    rw [hpq, eval_mul] at hmul
    exact nonneg_of_mul_nonneg_right hmul (hfpos x)
  refine ⟨q, a, b, ?_, hadeg, hbdeg, hqnonneg, ?_⟩
  · rw [hpq, hfsq]
  · rw [hpq, Polynomial.natDegree_mul hf0 hq0, hfdeg]
    omega

private theorem nonnegative_sq_add_sq_by_bound : ∀ n : ℕ, ∀ p : Polynomial ℝ,
    p.natDegree ≤ n → (∀ x : ℝ, 0 ≤ p.eval x) →
      ∃ a b : Polynomial ℝ,
        a.natDegree ≤ n / 2 ∧ b.natDegree ≤ n / 2 ∧ p = a ^ 2 + b ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro p hpdeg hp
      by_cases hdegree : p.natDegree = 0
      · have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegree
        have hcoeff : 0 ≤ p.coeff 0 := by
          have hpc := hp 0
          rw [hpC] at hpc
          simpa only [eval_C] using hpc
        refine ⟨C √(p.coeff 0), 0, by simp, by simp, ?_⟩
        calc
          p = C (p.coeff 0) := hpC
          _ = C (√(p.coeff 0) ^ 2) := by rw [Real.sq_sqrt hcoeff]
          _ = C √(p.coeff 0) ^ 2 + (0 : Polynomial ℝ) ^ 2 := by simp
      · have hpdegpos : 0 < p.natDegree := Nat.pos_of_ne_zero hdegree
        by_cases hrex : ∃ r : ℝ, p.IsRoot r
        · obtain ⟨r, hr⟩ := hrex
          have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hpdegpos
          obtain ⟨q, hpq, hqnonneg⟩ := sq_factor_of_nonnegative_root hp0 hp hr
          have hlbase : (X - C r : Polynomial ℝ) ≠ 0 := by
            intro hzero
            have hndzero : (X - C r : Polynomial ℝ).natDegree = 0 := by rw [hzero]; simp
            have hndone : (X - C r : Polynomial ℝ).natDegree = 1 := by simp
            omega
          have hl0 : (X - C r : Polynomial ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hlbase
          have hq0 : q ≠ 0 := by
            intro hq
            apply hp0
            rw [hpq, hq, mul_zero]
          have hqdeg : q.natDegree + 2 = p.natDegree := by
            rw [hpq, Polynomial.natDegree_mul hl0 hq0]
            have hl : (X - C r : Polynomial ℝ).natDegree = 1 := by simp
            rw [Polynomial.natDegree_pow, hl]
            omega
          have hqlt : q.natDegree < n := by omega
          obtain ⟨a, b, hadeg, hbdeg, hqab⟩ := ih q.natDegree hqlt q le_rfl hqnonneg
          let l : Polynomial ℝ := X - C r
          refine ⟨l * a, l * b, ?_, ?_, ?_⟩
          · apply le_trans Polynomial.natDegree_mul_le
            dsimp [l]
            have hl : (X - C r : Polynomial ℝ).natDegree = 1 := by simp
            rw [hl]
            omega
          · apply le_trans Polynomial.natDegree_mul_le
            dsimp [l]
            have hl : (X - C r : Polynomial ℝ).natDegree = 1 := by simp
            rw [hl]
            omega
          · rw [hpq, hqab]
            dsimp [l]
            ring
        · have hrex' : ∀ x : ℝ, ¬p.IsRoot x := by
            intro x hx
            exact hrex ⟨x, hx⟩
          obtain ⟨q, a₀, b₀, hpq, ha₀deg, hb₀deg, hqnonneg, hqdeg⟩ :=
            no_root_step hpdegpos hp hrex'
          have hqlt : q.natDegree < n := by omega
          obtain ⟨a, b, hadeg, hbdeg, hqab⟩ := ih q.natDegree hqlt q le_rfl hqnonneg
          refine ⟨a₀ * a - b₀ * b, a₀ * b + b₀ * a, ?_, ?_, ?_⟩
          · apply le_trans (Polynomial.natDegree_sub_le (a₀ * a) (b₀ * b))
            apply max_le
            · apply le_trans Polynomial.natDegree_mul_le
              omega
            · apply le_trans Polynomial.natDegree_mul_le
              omega
          · apply le_trans (Polynomial.natDegree_add_le (a₀ * b) (b₀ * a))
            apply max_le
            · apply le_trans Polynomial.natDegree_mul_le
              omega
            · apply le_trans Polynomial.natDegree_mul_le
              omega
          · rw [hpq, hqab]
            ring

/-- A nonnegative real polynomial of degree at most `2 * d` is a sum of two squares of degree at most `d`. -/
theorem nonnegative_eq_sq_add_sq {p : Polynomial ℝ} {d : ℕ}
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) (hdeg : p.natDegree ≤ 2 * d) :
    ∃ a b : Polynomial ℝ,
      a.natDegree ≤ d ∧ b.natDegree ≤ d ∧ p = a ^ 2 + b ^ 2 := by
  obtain ⟨a, b, hadeg, hbdeg, hab⟩ :=
    nonnegative_sq_add_sq_by_bound (2 * d) p hdeg hp
  refine ⟨a, b, ?_, ?_, hab⟩ <;> omega

#print axioms nonnegative_eq_sq_add_sq

end PolynomialSquares
