import SpectralWidthMinimax
import Mathlib.Tactic.FinCases

open scoped BigOperators
open SpectralSwapMargin SpectralWidthMinimax TSPRealTours

namespace LocalSpectralMargin

def tailDot {d : ℕ} (r : ℕ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => r ≤ i.val), u i * v i

noncomputable def tailSize {d : ℕ} (r : ℕ) (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (tailDot r u u)

def weighted {d : ℕ} (w u v : Fin d → ℝ) : ℝ := ∑ i, w i * (u i * v i)

theorem tail_bound {d : ℕ} (r : ℕ) (w u v : Fin d → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, r ≤ i.val → |w i| ≤ M) :
    |∑ i ∈ Finset.univ.filter (fun i : Fin d => r ≤ i.val), w i * (u i * v i)| ≤
      M * (tailSize r u * tailSize r v) := by
  let s : Finset (Fin d) := Finset.univ.filter (fun i => r ≤ i.val)
  change |∑ i ∈ s, w i * (u i * v i)| ≤ _
  calc
    _ ≤ ∑ i ∈ s, |w i * (u i * v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, M * (|u i| * |v i|) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hw i (Finset.mem_filter.mp hi).2)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = M * (∑ i ∈ s, |u i| * |v i|) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      have he := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |u i|) (fun i => |v i|)
      simpa [tailSize, tailDot, s, ← sq, sq_abs, sq] using he

/-- Projected residual bound: the residual vanishes on retained coordinates
after removing the isotropic baseline, and its discarded coefficients lie in `[0,δ]`. -/
theorem projected_bound {d : ℕ} (r : ℕ) (w u v : Fin d → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hzero : ∀ i, i.val < r → w i = 0)
    (htail : ∀ i, r ≤ i.val → 0 ≤ w i ∧ w i ≤ δ) :
    |2 * weighted w u v| ≤ δ * (tailSize r u * tailSize r v + |tailDot r u v|) := by
  let s : Finset (Fin d) := Finset.univ.filter (fun i => r ≤ i.val)
  have hw : weighted w u v = ∑ i ∈ s, w i * (u i * v i) := by
    unfold weighted
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => by
      rw [hzero i (lt_of_not_ge (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))), zero_mul])
  have hmid : ∀ i, r ≤ i.val → |w i - δ / 2| ≤ δ / 2 := by
    intro i hi
    obtain ⟨hl, hu⟩ := htail i hi
    rw [abs_le]
    constructor <;> linarith
  have h := tail_bound r (fun i => w i - δ / 2) u v (δ / 2) (by linarith) hmid
  have hsplit : 2 * weighted w u v =
      2 * (∑ i ∈ s, (w i - δ / 2) * (u i * v i)) + δ * tailDot r u v := by
    rw [hw]
    simp only [tailDot, Finset.mul_sum, ← Finset.sum_add_distrib, s]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith only [h]

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A directly checked local error margin, for both orientations, suffices just like
a global uniform error margin. -/
theorem local_star_excludes (c s : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (a b x z : V) (hxa : x ≠ a) (hxb : x ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      |gain c a b x y - gain s a b x y| < gain s a b x y ∧
      |gain c a b y x - gain s a b y x| < gain s a b y x)
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  have witness (l₀ : List V) (ht₀ : IsTour a l₀) (hh : l₀.head? = some b) :
      ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l₀ a := by
    obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hh
    apply RobustTwoOptWitness.starImprovement c hc a b x z hxa hxb hza hzb hzx _ tail ht₀
    intro y hya hyb hyx
    obtain ⟨h₁,h₂⟩ := hgain y hya hyb hyx
    have e₁ := neg_abs_le (gain c a b x y - gain s a b x y)
    have e₂ := neg_abs_le (gain c a b y x - gain s a b y x)
    simp only [gain] at e₁ e₂ h₁ h₂
    constructor
    · linarith only [e₁, h₁]
    · linarith only [e₂, h₂, hc y x]
  rcases he with hh | hh
  · exact witness l ht hh
  · have htr : IsTour a l.reverse := by
      simpa only [IsTour, List.nodup_reverse, List.mem_reverse] using ht
    rw [pathCost_reverse c hc]
    exact witness l.reverse htr (List.head?_reverse.trans hh)


omit [DecidableEq V] in
theorem comb_sub {d : ℕ} (z : V → Fin d → ℝ) (u v : V → ℝ) :
    comb z (u - v) = comb z u - comb z v := by
  simp [comb, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

omit [DecidableEq V] in
theorem comb_add {d : ℕ} (z : V → Fin d → ℝ) (u v : V → ℝ) :
    comb z (u + v) = comb z u + comb z v := by
  simp [comb, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem comb_diff {d : ℕ} (z : V → Fin d → ℝ) (a b : V) :
    comb z (diff a b) = z a - z b := by
  rw [diff, comb_sub]
  simp [comb, unit, ite_smul]

theorem quad_polar {d : ℕ} (w u v : Fin d → ℝ) :
    quad w (u + v) - quad w (u - v) = 4 * weighted w u v := by
  simp only [quad, weighted, Pi.add_apply, Pi.sub_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

noncomputable def radius {d : ℕ} (r : ℕ) (δ : ℝ) (u v : Fin d → ℝ) : ℝ :=
  δ * (tailSize r u * tailSize r v + |tailDot r u v|)

/-- The projected bound for the actual minimax-width squared-distance embedding. -/
theorem diagonal_gain_error {r d : ℕ} (h : r < d) (lam : Fin d → ℝ) (last : Fin d)
    (hMin : ∀ i, lam last ≤ lam i)
    (hTail : ∀ i : Fin d, r ≤ i.val → lam i ≤ lam ⟨r,h⟩)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (z : V → Fin d → ℝ)
    (hNorm : ∀ f, (∑ i, f i) = 0 → energy (comb z f) = dot f f)
    (hDiag : ∀ f, (∑ i, f i) = 0 → quad lam (comb z f) = bil (raw c 0) f f)
    (a b x y : V) (hab : a ≠ b) (hax : a ≠ x) (_hbx : b ≠ x)
    (_hay : a ≠ y) (hby : b ≠ y) (hxy : x ≠ y) :
    let s := sqdist (fun i => factor h lam (lam last) (z i))
    |gain c a b x y - gain s a b x y| ≤
      radius r (lam ⟨r,h⟩ - lam last) (z a - z y) (z x - z b) := by
  intro s
  let L := factor h lam (lam last)
  let p := fun i => L (z i)
  let R := raw c s
  let w : Fin d → ℝ := fun i => if i.val < r then 0 else lam i - lam last
  let u := diff a y
  let v := diff x b
  have hs : ∀ i j, s i j = s j i := sqdist_symm p
  have hR : ∀ i j, R i j = R j i := raw_symm c s hc (sqdist_symm p)
  have hform (f : V → ℝ) (hf : (∑ i, f i) = 0) :
      bil R f f = lam last * dot f f + quad w (comb z f) := by
    have hcomb : comb p f = L (comb z f) := by simp [comb, p, map_sum]
    show bil (raw c (sqdist p)) f f = _
    rw [residual_form c p f hf, hcomb, ← hNorm f hf, ← hDiag f hf]
    change quad lam (comb z f) - energy (factor h lam (lam last) (comb z f)) = _
    rw [factor_energy h lam (lam last) hMin]
    simp only [quad, energy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold w; split <;> ring)
  have horth : dot u v = 0 := by
    simp [u, v, dot_diff, hax, hab, hxy.symm, hby.symm]
  have hup : (∑ i, (u + v) i) = 0 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [show (∑ i, u i) = 0 from zero_sum_diff a y,
        show (∑ i, v i) = 0 from zero_sum_diff x b, zero_add]
  have hum : (∑ i, (u - v) i) = 0 := by
    simp [u, v, Pi.sub_apply, Finset.sum_sub_distrib, diff, unit]
  have hdot : dot (u + v) (u + v) = dot (u - v) (u - v) := by
    let I : V → V → ℝ := fun i j => if i = j then 1 else 0
    have hh : bil I u v = 0 := by
      simpa only [dot_bil, I] using horth
    have hIs : ∀ i j, I i j = I j i := fun i j => by simp [I, eq_comm]
    simp only [dot_bil]
    change bil I (u + v) (u + v) = bil I (u - v) (u - v)
    simp [bil_add_left, bil_add_right, bil_sub_left, bil_sub_right, bil_symm I hIs v u, hh]
  have hpolar : bil R (u + v) (u + v) - bil R (u - v) (u - v) = 4 * bil R u v := by
    simp only [bil_add_left, bil_add_right, bil_sub_left, bil_sub_right, bil_symm R hR v u]
    ring
  have hweighted : bil R u v = weighted w (z a - z y) (z x - z b) := by
    rw [hform _ hup, hform _ hum, hdot, comb_add, comb_sub] at hpolar
    have hp := quad_polar w (comb z u) (comb z v)
    dsimp [u, v] at hp
    rw [comb_diff, comb_diff] at hp
    dsimp [u, v] at hpolar
    rw [comb_diff, comb_diff] at hpolar
    linarith only [hp, hpolar]
  have hg : gain c a b x y - gain s a b x y = 2 * bil R u v := by
    simp only [u, v, bil_diff, hR y x, hR y b, gain, R, raw, hc y x, hc y b,
      hs y x, hs y b]
    ring
  rw [hg, hweighted]
  apply projected_bound
  · exact sub_nonneg.mpr (hMin _)
  · intro i hi
    simp [w, hi]
  · intro i hi
    simp [w, Nat.not_lt.mpr hi, sub_nonneg.mpr (hMin _), hTail i hi]


/-- Local projection margins in a supplied orthonormal diagonalization give
exact exclusion from every optimal tour without a uniform gain threshold. -/
theorem diagonal_local_star_excludes {r d : ℕ} (h : r < d) (lam : Fin d → ℝ) (last : Fin d)
    (hMin : ∀ i, lam last ≤ lam i)
    (hTail : ∀ i : Fin d, r ≤ i.val → lam i ≤ lam ⟨r,h⟩)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (z : V → Fin d → ℝ)
    (hNorm : ∀ f, (∑ i, f i) = 0 → energy (comb z f) = dot f f)
    (hDiag : ∀ f, (∑ i, f i) = 0 → quad lam (comb z f) = bil (raw c 0) f f)
    (a b x v : V) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hvx : v ≠ x)
    (hGain : let s := sqdist (fun i => factor h lam (lam last) (z i))
      let δ := lam ⟨r,h⟩ - lam last
      ∀ y, y ≠ a → y ≠ b → y ≠ x →
        radius r δ (z a - z y) (z x - z b) < gain s a b x y ∧
        radius r δ (z a - z x) (z y - z b) < gain s a b y x)
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  apply local_star_excludes c (sqdist (fun i => factor h lam (lam last) (z i))) hc
    a b x v hxa hxb hva hvb hvx _ l ht he
  intro y hya hyb hyx
  obtain ⟨h₁,h₂⟩ := hGain y hya hyb hyx
  exact ⟨(diagonal_gain_error h lam last hMin hTail c hc z hNorm hDiag
    a b x y hab hxa.symm hxb.symm hya.symm hyb.symm hyx.symm).trans_lt h₁,
    (diagonal_gain_error h lam last hMin hTail c hc z hNorm hDiag
    a b y x hab hya.symm hyb.symm hxa.symm hxb.symm hyx).trans_lt h₂⟩

#print axioms diagonal_local_star_excludes

namespace SixPoint

def X (i : Fin 6) : ℝ := if i.val = 0 then 0 else if i.val = 1 then 20 else
  if i.val = 2 then 8 else if i.val = 3 then 12 else if i.val = 4 then 9 else 11

def Y (i : Fin 6) : ℝ := if i.val = 4 ∨ i.val = 5 then 8 else 0

def nominal (i j : Fin 6) : ℝ := (X i - X j)^2

def actual (i j : Fin 6) : ℝ := nominal i j + (Y i - Y j)^2

theorem actual_symm (i j : Fin 6) : actual i j = actual j i := by
  unfold actual nominal
  ring

omit [Fintype V] [DecidableEq V] in
/-- The directly computed rank-one tail error follows from one pairwise difference per vector. -/
theorem rank_one_error (s : V → V → ℝ) (t : V → ℝ) (a b i j : V) :
    gain (fun x y => s x y + (t x - t y)^2) a b i j - gain s a b i j =
      2 * (t a - t j) * (t i - t b) := by
  simp only [gain]
  ring

theorem all_local (i j : Fin 6) (hi0 : i ≠ 0) (hi1 : i ≠ 1)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hij : i ≠ j) :
    34 ≤ gain nominal 0 1 i j - |gain actual 0 1 i j - gain nominal 0 1 i j| := by
  rw [show gain actual 0 1 i j - gain nominal 0 1 i j =
    2 * (Y 0 - Y j) * (Y i - Y 1) from rank_one_error nominal Y 0 1 i j]
  fin_cases i <;> fin_cases j <;>
    norm_num [gain, nominal, X, Y, Fin.reduceFinMk, Fin.val_succ] at *

theorem excludes (l : List (Fin 6)) (ht : IsTour 0 l)
    (he : l.head? = some 1 ∨ l.getLast? = some 1) :
    ∃ l', IsTour 0 l' ∧ pathCost actual 0 l' 0 < pathCost actual 0 l 0 := by
  apply local_star_excludes actual nominal actual_symm 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) _ l ht he
  intro y hy0 hy1 hy2
  have h₁ := all_local 2 y (by decide) (by decide) hy0 hy1 hy2.symm
  have h₂ := all_local y 2 hy0 hy1 (by decide) (by decide) hy2
  constructor <;> linarith

/-- For every witness vertex the two-orientation star condition for the
512/3 global threshold fails. -/
theorem global_star_fails (x : Fin 6) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ y, y ≠ (0 : Fin 6) ∧ y ≠ 1 ∧ y ≠ x ∧
      (gain nominal 0 1 x y ≤ 512 / 3 ∨ gain nominal 0 1 y x ≤ 512 / 3) := by
  fin_cases x
  · exact (hx0 rfl).elim
  · exact (hx1 rfl).elim
  · refine ⟨⟨3, by decide⟩, by decide, by decide, by decide, Or.inr ?_⟩
    norm_num [gain, nominal, X, Fin.reduceFinMk, Fin.val_succ]
  · refine ⟨2, by decide, by decide, by decide, Or.inl ?_⟩
    norm_num [gain, nominal, X, Fin.reduceFinMk, Fin.val_succ]
  · refine ⟨⟨3, by decide⟩, by decide, by decide, by decide, Or.inr ?_⟩
    norm_num [gain, nominal, X, Fin.reduceFinMk, Fin.val_succ]
  · refine ⟨2, by decide, by decide, by decide, Or.inl ?_⟩
    norm_num [gain, nominal, X, Fin.reduceFinMk, Fin.val_succ]

theorem moments :
    ((∑ i, (X i - 10)) = 0) ∧ ((∑ i, (Y i - 8 / 3)) = 0) ∧
    (∑ i, (X i - 10)^2) = 210 ∧ (∑ i, (Y i - 8 / 3)^2) = 256 / 3 ∧
    (∑ i, (X i - 10) * (Y i - 8 / 3)) = 0 := by
  norm_num [Fin.sum_univ_succ, X, Y, Fin.reduceFinMk, Fin.val_succ]

end SixPoint

#print axioms SixPoint.all_local
#print axioms SixPoint.excludes
#print axioms SixPoint.global_star_fails
#print axioms SixPoint.moments
#print axioms diagonal_gain_error
#print axioms projected_bound
#print axioms local_star_excludes
end LocalSpectralMargin
