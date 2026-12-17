import LayerMean
import Mathlib.Tactic

/-!
An odd Chebyshev filter bounds the mass on the zero layer.
-/

namespace DirectedGap

open Finset

noncomputable section

private def oddFilter (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 3 - Polynomial.C (4 / (n + 1 : ℝ)) * Polynomial.X
  | d + 2 =>
      2 * (1 - Polynomial.C (2 / (n + 1 : ℝ)) * Polynomial.X) * oddFilter n (d + 1) -
        oddFilter n d

private theorem oddFilter_degree (n d : ℕ) : (oddFilter n d).natDegree ≤ d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [oddFilter]
  | one =>
      rw [oddFilter]
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · exact (Polynomial.natDegree_mul_le (p := Polynomial.C (4 / (n + 1 : ℝ)))
          (q := Polynomial.X)).trans (by simp)
  | more d hd hd' =>
      rw [oddFilter]
      have hlinear : (1 - Polynomial.C (2 / (n + 1 : ℝ)) * Polynomial.X).natDegree ≤ 1 := by
        apply (Polynomial.natDegree_sub_le _ _).trans
        apply max_le
        · simp
        · exact (Polynomial.natDegree_mul_le
            (p := Polynomial.C (2 / (n + 1 : ℝ))) (q := Polynomial.X)).trans (by simp)
      have htwo : ((2 : Polynomial ℝ) *
          (1 - Polynomial.C (2 / (n + 1 : ℝ)) * Polynomial.X)).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_mul_le_of_le (m := 0) (n := 1) (by simp) hlinear
      have hfull : (2 * (1 - Polynomial.C (2 / (n + 1 : ℝ)) * Polynomial.X) *
          oddFilter n (d + 1)).natDegree ≤ d + 2 := by
        exact (Polynomial.natDegree_mul_le_of_le (m := 1) (n := d + 1) htwo hd').trans (by omega)
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hfull (hd.trans (by omega)))

private theorem oddFilter_zero (n d : ℕ) :
    (oddFilter n d).eval 0 = 2 * (d : ℝ) + 1 := by
  induction d using Nat.twoStepInduction with
  | zero => simp [oddFilter]
  | one => norm_num [oddFilter]
  | more d hd hd' =>
      rw [oddFilter, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, hd, hd']
      push_cast
      ring

private theorem oddFilter_identity (n d : ℕ) (x : ℝ) :
    let z := x / (n + 1 : ℝ)
    let t := 1 - 2 * z
    ((oddFilter n (d + 1)).eval x - t * (oddFilter n d).eval x) ^ 2 +
        4 * z * (1 - z) * (oddFilter n d).eval x ^ 2 = 4 * (1 - z) := by
  induction d with
  | zero =>
      dsimp only
      simp [oddFilter]
      ring
  | succ d ih =>
      dsimp only at ih ⊢
      rw [show d + 1 + 1 = d + 2 by omega, oddFilter, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp only [hn] at ih ⊢
      ring_nf at ih ⊢
      nlinarith [ih]

private theorem oddFilter_bound {n d k : ℕ} (hk : k ≤ n) (hk0 : k ≠ 0) :
    (k : ℝ) * (oddFilter n d).eval (k : ℝ) ^ 2 ≤ n + 1 := by
  let z : ℝ := k / (n + 1 : ℝ)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hz0 : 0 < z := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hn
  have hz1 : z < 1 := by
    rw [div_lt_one hn]
    exact_mod_cast Nat.lt_succ_of_le hk
  have hid := oddFilter_identity n d (k : ℝ)
  dsimp only at hid
  change ((oddFilter n (d + 1)).eval (k : ℝ) -
      (1 - 2 * z) * (oddFilter n d).eval (k : ℝ)) ^ 2 +
      4 * z * (1 - z) * (oddFilter n d).eval (k : ℝ) ^ 2 = 4 * (1 - z) at hid
  have hsquare : 0 ≤
      ((oddFilter n (d + 1)).eval (k : ℝ) -
        (1 - 2 * z) * (oddFilter n d).eval (k : ℝ)) ^ 2 := sq_nonneg _
  have hzprod : 0 < 4 * (1 - z) := by
    have : 0 < 1 - z := sub_pos.mpr hz1
    positivity
  have hp2 : 0 ≤ (oddFilter n d).eval (k : ℝ) ^ 2 := sq_nonneg _
  have hscaled : z * (oddFilter n d).eval (k : ℝ) ^ 2 ≤ 1 := by
    nlinarith
  calc
    (k : ℝ) * (oddFilter n d).eval (k : ℝ) ^ 2 =
        (n + 1 : ℝ) * (z * (oddFilter n d).eval (k : ℝ) ^ 2) := by
          dsimp only [z]
          field_simp
    _ ≤ (n + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hscaled (le_of_lt hn)
    _ = n + 1 := by ring

/-- The filtered cut inequalities bound the mass on the zero layer. -/
theorem cut_filter {Ω : Type} (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : μ 1 = 1)
    (hpos : ∀ f : Ω → ℝ, (∀ s, 0 ≤ f s) → 0 ≤ μ f)
    (n d : ℕ) (k : Ω → ℕ) (hk : ∀ s, k s ≤ n)
    (h : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      0 ≤ μ (fun s ↦ p.eval (k s : ℝ) ^ 2 * ((k s : ℝ) - 1))) :
    (2 * (d : ℝ) + 1) ^ 2 * μ (fun s ↦ if k s = 0 then 1 else 0) ≤ n + 1 := by
  let p := oddFilter n d
  let mass : Ω → ℝ := fun s ↦ if k s = 0 then 1 else 0
  let residual : Ω → ℝ :=
    fun s ↦ p.eval (k s : ℝ) ^ 2 * ((k s : ℝ) - 1)
  have hres : 0 ≤ μ residual := h p (oddFilter_degree n d)
  have hpoint (s : Ω) :
      residual s ≤ (n + 1 : ℝ) - (2 * (d : ℝ) + 1) ^ 2 * mass s := by
    by_cases hzero : k s = 0
    · simp [residual, mass, p, hzero, oddFilter_zero]
      positivity
    · have hbound := oddFilter_bound (hk s) hzero (d := d)
      have hsquare : 0 ≤ p.eval (k s : ℝ) ^ 2 := sq_nonneg _
      simp only [mass, hzero, if_false, mul_zero, sub_zero]
      dsimp only [residual, p]
      have hcast : ((k s : ℝ) - 1) ≤ k s := by norm_num
      exact (mul_le_mul_of_nonneg_left hcast hsquare).trans (by simpa [mul_comm] using hbound)
  have hdiff : 0 ≤ μ (fun s ↦
      ((n + 1 : ℝ) - (2 * (d : ℝ) + 1) ^ 2 * mass s) - residual s) := by
    apply hpos
    intro s
    exact sub_nonneg.mpr (hpoint s)
  have heq : μ (fun s ↦
      ((n + 1 : ℝ) - (2 * (d : ℝ) + 1) ^ 2 * mass s) - residual s) =
      (n + 1 : ℝ) - (2 * (d : ℝ) + 1) ^ 2 * μ mass - μ residual := by
    rw [show (fun s ↦ ((n + 1 : ℝ) - (2 * (d : ℝ) + 1) ^ 2 * mass s) -
        residual s) = (n + 1 : ℝ) • (1 : Ω → ℝ) -
          (2 * (d : ℝ) + 1) ^ 2 • mass - residual by
      funext s
      simp
      ]
    rw [μ.map_sub, μ.map_sub, μ.map_smul, μ.map_smul, hnorm]
    simp only [smul_eq_mul, mul_one]
  rw [heq] at hdiff
  change (2 * (d : ℝ) + 1) ^ 2 * μ mass ≤ n + 1
  nlinarith

#print axioms cut_filter

end

end DirectedGap
