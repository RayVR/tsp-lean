import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpectralSwapMargin

open scoped BigOperators
namespace SpectralWidthMinimax

def energy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2
def quad {d : ℕ} (lam : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, lam i * x i ^ 2

theorem energy_pos {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < energy x := by
  classical
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

def extend {r d : ℕ} (_h : r < d) :
    (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := if hi : i.val < r + 1 then x ⟨i.val, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i.val < r + 1 <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i.val < r + 1 <;> simp [hi]

theorem extend_injective {r d : ℕ} (h : r < d) :
    Function.Injective (extend h) := by
  intro x y he
  funext i
  have hei := congrFun he (Fin.castLE h i)
  simpa [extend, i.isLt] using hei

theorem kernel_top {r d : ℕ} (h : r < d)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    ∃ x : Fin d → ℝ, x ≠ 0 ∧ L x = 0 ∧ ∀ i, r < i.val → x i = 0 := by
  classical
  let F := L.comp (extend h)
  have hn : ¬ Function.Injective F := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp at hh
  change ¬ (∀ u v, F u = F v → u = v) at hn
  push_neg at hn
  obtain ⟨u, v, huv, hne⟩ := hn
  refine ⟨extend h (u - v), ?_, ?_, ?_⟩
  · intro hz
    have hzero : extend h (u - v) = extend h 0 := by simpa using hz
    exact hne (sub_eq_zero.mp (extend_injective h hzero))
  · change F (u - v) = 0
    rw [map_sub, huv, sub_self]
  · intro i hi
    change (if hi' : i.val < r + 1 then (u - v) ⟨i.val, hi'⟩ else 0) = 0
    rw [dif_neg (by omega : ¬ i.val < r + 1)]

/-- Width lower bound for every Gram correction with an r-coordinate factor.
No alignment between that factor and the diagonal energy is required. -/
theorem lower {r d : ℕ} (h : r < d) (last : Fin d) (lam : Fin d → ℝ)
    (hTop : ∀ i : Fin d, i.val ≤ r → lam ⟨r,h⟩ ≤ lam i)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (m M : ℝ)
    (hRay : ∀ x, m * energy x ≤ quad lam x - energy (L x) ∧
      quad lam x - energy (L x) ≤ M * energy x) :
    lam ⟨r,h⟩ - lam last ≤ M - m := by
  classical
  obtain ⟨x, hx, hL, hxzero⟩ := kernel_top h L
  have hpos := energy_pos hx
  have hu := (hRay x).2
  rw [hL] at hu
  simp [energy] at hu
  have hlo : lam ⟨r,h⟩ * energy x ≤ quad lam x := by
    rw [energy, Finset.mul_sum, quad]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val ≤ r
    · exact mul_le_mul_of_nonneg_right (hTop i hi) (sq_nonneg _)
    · simp [hxzero i (by omega)]
  have hM : lam ⟨r,h⟩ ≤ M := by
    apply le_of_mul_le_mul_right _ hpos
    exact hlo.trans (by simpa [energy] using hu)
  let b : Fin d → ℝ := fun i => if i = last then 1 else 0
  have hb : energy b = 1 := by simp [energy, b, apply_ite]
  have hqb : quad lam b = lam last := by simp [quad, b, apply_ite, mul_ite]
  have hLb : 0 ≤ energy (L b) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hl := (hRay b).1
  rw [hb, hqb, mul_one] at hl
  linarith

noncomputable def factor {r d : ℕ} (h : r < d) (lam : Fin d → ℝ) (b : ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x i := Real.sqrt (lam (Fin.castLE (Nat.le_of_lt h) i) - b) *
    x (Fin.castLE (Nat.le_of_lt h) i)
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem factor_energy {r d : ℕ} (h : r < d) (lam : Fin d → ℝ) (b : ℝ)
    (hMin : ∀ i, b ≤ lam i) (x : Fin d → ℝ) :
    energy (factor h lam b x) =
    ∑ i : Fin d, if i.val < r then (lam i - b) * x i ^ 2 else 0 := by
  classical
  let e : Fin r ↪ Fin d := ⟨Fin.castLE (Nat.le_of_lt h), Fin.castLE_injective _⟩
  let g : Fin d → ℝ := fun i => if i.val < r then (lam i - b) * x i ^ 2 else 0
  change energy (factor h lam b x) = ∑ i, g i
  calc
    energy (factor h lam b x) = ∑ j : Fin r, g (e j) := by
      apply Finset.sum_congr rfl
      intro j _
      change (Real.sqrt (lam (e j) - b) * x (e j)) ^ 2 = g (e j)
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hMin _))]
      simp [g, e, j.isLt]
    _ = ∑ i ∈ (Finset.univ : Finset (Fin r)).map e, g i := by rw [Finset.sum_map]
    _ = ∑ i, g i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ i.val < r := by
        intro hr
        exact hi (Finset.mem_map.mpr ⟨⟨i.val,hr⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [g, hn]

/-- An r-coordinate PSD correction attains the target width in a diagonal
basis: retained directions are lowered to the bottom eigenvalue, not zero. -/
theorem upper {r d : ℕ} (h : r < d) (lam : Fin d → ℝ) (b : ℝ)
    (hMin : ∀ i, b ≤ lam i)
    (hTail : ∀ i : Fin d, r ≤ i.val → lam i ≤ lam ⟨r,h⟩) (x : Fin d → ℝ) :
    b * energy x ≤ quad lam x - energy (factor h lam b x) ∧
    quad lam x - energy (factor h lam b x) ≤ lam ⟨r,h⟩ * energy x := by
  rw [factor_energy h lam b hMin, quad, energy, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · by_cases hi : i.val < r
    · simp only [if_pos hi]
      ring_nf
      exact le_rfl
    · simp only [if_neg hi, sub_zero]
      exact mul_le_mul_of_nonneg_right (hMin i) (sq_nonneg _)
  · by_cases hi : i.val < r
    · simp only [if_pos hi]
      have hiden : lam i * x i ^ 2 - (lam i - b) * x i ^ 2 = b * x i ^ 2 := by ring
      rw [hiden]
      exact mul_le_mul_of_nonneg_right (hMin _) (sq_nonneg _)
    · simp only [if_neg hi, sub_zero]
      exact mul_le_mul_of_nonneg_right (hTail i (by omega)) (sq_nonneg _)

theorem minimax {r d : ℕ} (h : r < d) (last : Fin d) (lam : Fin d → ℝ)
    (hMin : ∀ i, lam last ≤ lam i)
    (hTop : ∀ i : Fin d, i.val ≤ r → lam ⟨r,h⟩ ≤ lam i)
    (hTail : ∀ i : Fin d, r ≤ i.val → lam i ≤ lam ⟨r,h⟩) :
    (∃ L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ), ∀ x,
        lam last * energy x ≤ quad lam x - energy (L x) ∧
        quad lam x - energy (L x) ≤ lam ⟨r,h⟩ * energy x) ∧
    ∀ (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (m M : ℝ),
      (∀ x, m * energy x ≤ quad lam x - energy (L x) ∧
        quad lam x - energy (L x) ≤ M * energy x) →
      lam ⟨r,h⟩ - lam last ≤ M - m := by
  exact ⟨⟨factor h lam (lam last), upper h lam (lam last) hMin hTail⟩,
    fun L m M hRay => lower h last lam hTop L m M hRay⟩


open SpectralSwapMargin
open TSPRealTours
variable {V : Type*} [Fintype V] [DecidableEq V]

def comb {d : ℕ} (z : V → Fin d → ℝ) (x : V → ℝ) : Fin d → ℝ :=
  ∑ i, x i • z i

def sqdist {r : ℕ} (p : V → Fin r → ℝ) (i j : V) : ℝ :=
  energy (p i - p j)

omit [Fintype V] [DecidableEq V] in
theorem sqdist_symm {r : ℕ} (p : V → Fin r → ℝ) (i j : V) :
    sqdist p i j = sqdist p j i := by
  simp only [sqdist, energy, Pi.sub_apply]
  exact Finset.sum_congr rfl (fun k _ => by ring)

omit [DecidableEq V] in
theorem sqdist_quadratic {r : ℕ} (p : V → Fin r → ℝ) (f : V → ℝ)
    (hf : ∑ i, f i = 0) :
    bil (raw (sqdist p) 0) f f = energy (comb p f) := by
  classical
  have h1 (k : Fin r) :
      ∑ i, ∑ j, (p i k - p j k)^2 * f i * f j =
        -2 * (∑ i, f i * p i k)^2 := by
    have hp (i j : V) : (p i k - p j k)^2 * f i * f j =
      (p i k ^ 2 * f i) * f j + f i * (p j k ^ 2 * f j) -
        2 * (f i * p i k) * (f j * p j k) := by ring
    have hA : (∑ i, ∑ j, (p i k ^ 2 * f i) * f j) = 0 := by
      simp only [← Finset.mul_sum, hf, mul_zero, Finset.sum_const_zero]
    have hB : (∑ i, ∑ j, f i * (p j k ^ 2 * f j)) = 0 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hf, zero_mul]
    have hC : (∑ i, ∑ j, 2 * (f i * p i k) * (f j * p j k)) =
        2 * (∑ i, f i * p i k)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, hC]
    ring
  simp only [bil, raw, Pi.zero_apply, sub_zero, sqdist, energy, Pi.sub_apply, comb,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrew (i j : V) : -(∑ k, (p i k - p j k)^2) / 2 * f i * f j =
      ∑ k, (-1/2 : ℝ) * ((p i k - p j k)^2 * f i * f j) := by
    rw [show (∑ k, (-1/2 : ℝ) * ((p i k - p j k)^2 * f i * f j)) =
      ∑ k, ((-1/2 : ℝ) * (p i k - p j k)^2) * f i * f j by
      exact Finset.sum_congr rfl (fun k _ => by ring)]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp only [hrew]
  calc
    (∑ i, ∑ j, ∑ k, (-1/2 : ℝ) * ((p i k - p j k)^2 * f i * f j)) =
        ∑ k, ∑ i, ∑ j, (-1/2 : ℝ) * ((p i k - p j k)^2 * f i * f j) := by
      conv_lhs => enter [2, i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ k, (∑ i, f i * p i k)^2 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [← Finset.mul_sum, h1]
      ring

omit [DecidableEq V] in
theorem residual_form {r : ℕ} (c : V → V → ℝ) (p : V → Fin r → ℝ) (f : V → ℝ)
    (hf : ∑ i, f i = 0) :
    bil (raw c (sqdist p)) f f = bil (raw c 0) f f - energy (comb p f) := by
  rw [← sqdist_quadratic p f hf]
  simp only [bil, raw, Pi.zero_apply, sub_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- A verified diagonal form on zero-sum cost vectors constructs a squared
Euclidean r-coordinate surrogate and supplies the exact two-opt margin. -/
theorem diagonal_star_excludes {r d : ℕ} (h : r < d) (lam : Fin d → ℝ) (last : Fin d)
    (hMin : ∀ i, lam last ≤ lam i)
    (hTail : ∀ i : Fin d, r ≤ i.val → lam i ≤ lam ⟨r,h⟩)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (z : V → Fin d → ℝ)
    (hNorm : ∀ f, (∑ i, f i) = 0 → energy (comb z f) = dot f f)
    (hDiag : ∀ f, (∑ i, f i) = 0 → quad lam (comb z f) = bil (raw c 0) f f)
    (a b x v : V) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hvx : v ≠ x)
    (hGain : let s := sqdist (fun i => factor h lam (lam last) (z i))
      ∀ y, y ≠ a → y ≠ b → y ≠ x →
        2 * (lam ⟨r,h⟩ - lam last) < gain s a b x y ∧
        2 * (lam ⟨r,h⟩ - lam last) < gain s a b y x)
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  let L := factor h lam (lam last)
  let p := fun i => L (z i)
  let s := sqdist p
  apply star_excludes c s (raw c s) 0 (lam last) (lam ⟨r,h⟩) hc
    (raw_symm c s hc (sqdist_symm p)) _ _ a b x v hab hxa hxb hva hvb hvx hGain l ht he
  · intro i j _
    simp only [raw, Pi.zero_apply]
    ring
  · intro f hf
    have hcomb : comb p f = L (comb z f) := by
      simp [comb, p, map_sum]
    rw [residual_form c p f hf, hcomb, ← hNorm f hf, ← hDiag f hf]
    exact upper h lam (lam last) hMin hTail (comb z f)

/-- In an arbitrary-size network, a marked edge spanning the ends of a strip
is excluded if all other points lie in its central band and the Gram
perturbation has width less than six. The table itself need not be Euclidean. -/
theorem strip_excludes (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (t : V → ℝ) (m M : ℝ) (hw : M - m < 6)
    (hRay : ∀ f, (∑ i, f i) = 0 →
      m * dot f f ≤ bil (raw c (fun i j => (t i - t j)^2)) f f ∧
      bil (raw c (fun i j => (t i - t j)^2)) f f ≤ M * dot f f)
    (a b x v : V) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hvx : v ≠ x)
    (ha : t a = -3) (hb : t b = 3) (hx : t x = 0)
    (hband : ∀ y, y ≠ a → y ≠ b → y ≠ x → -1 ≤ t y ∧ t y ≤ 1)
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  let s : V → V → ℝ := fun i j => (t i - t j)^2
  have hs : ∀ i j, s i j = s j i := by
    intro i j
    dsimp [s]
    ring
  apply star_excludes c s (raw c s) 0 m M hc (raw_symm c s hc hs) _ hRay
    a b x v hab hxa hxb hva hvb hvx _ l ht he
  · intro i j _
    simp only [raw, Pi.zero_apply]
    ring
  · intro y hya hyb hyx
    obtain ⟨hyL, hyU⟩ := hband y hya hyb hyx
    simp only [gain, s, ha, hb, hx]
    constructor <;> nlinarith

#print axioms kernel_top
#print axioms lower
#print axioms factor_energy
#print axioms upper
#print axioms minimax
#print axioms sqdist_quadratic
#print axioms diagonal_star_excludes
#print axioms strip_excludes
end SpectralWidthMinimax
