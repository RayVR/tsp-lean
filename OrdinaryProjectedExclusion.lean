import LocalSpectralMargin
import Mathlib.Analysis.InnerProductSpace.Basic

open TSPRealTours SpectralSwapMargin
open scoped InnerProductSpace

namespace OrdinaryProjectedExclusion

/-- Ordinary length with an orthogonal retained/discarded decomposition. -/
noncomputable def ordinary (p t : ℝ) : ℝ := Real.sqrt (p^2 + t^2)

theorem ordinary_sq (p t : ℝ) :
    ordinary p t ^ 2 = p^2 + t^2 := by
  unfold ordinary
  exact Real.sq_sqrt (by positivity)

theorem ordinary_nonneg (p t : ℝ) : 0 ≤ ordinary p t :=
  Real.sqrt_nonneg _

theorem inflation_nonneg (p t : ℝ) : 0 ≤ ordinary p t - p := by
  have hsq := ordinary_sq p t
  have h := ordinary_nonneg p t
  by_contra! hn
  have hp : 0 < p - ordinary p t := by linarith only [hn]
  have ha : 0 < p + ordinary p t := by linarith only [hp,h]
  nlinarith only [hsq, mul_pos hp ha, sq_nonneg t]

/-- A division-free upper inflation certificate, valid even if the projected
length vanishes. Its quadratic condition is also necessary given nonnegative
projected length and radius. -/
theorem inflation_le_iff (p t R : ℝ) (hp : 0 ≤ p) (hR : 0 ≤ R) :
    ordinary p t - p ≤ R ↔ t^2 ≤ 2 * p * R + R^2 := by
  have hsq := ordinary_sq p t
  have hnon := ordinary_nonneg p t
  constructor
  · intro h
    have ha : 0 ≤ p + R - ordinary p t := by linarith only [h]
    have hb : 0 ≤ p + R + ordinary p t := by positivity
    nlinarith only [hsq, mul_nonneg ha hb]
  · intro h
    by_contra! hc
    have ha : 0 < ordinary p t - (p + R) := by linarith only [hc]
    have hb : 0 < ordinary p t + (p + R) := by linarith only [ha,hp,hR]
    nlinarith only [hsq,h,mul_pos ha hb]

/-- A usable rational inflation upper bound whenever the retained length is positive. -/
theorem inflation_le_ratio (p t : ℝ) (hp : 0 < p) :
    ordinary p t - p ≤ t^2 / (2*p) := by
  let r : ℝ := t^2 / (2*p)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmul : r * (2*p) = t^2 := by
    dsimp [r]
    exact div_mul_cancel₀ _ (by positivity)
  apply (inflation_le_iff p t r hp.le hr).mpr
  nlinarith only [hmul, sq_nonneg r]

theorem inflation_le_tail (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    ordinary p t - p ≤ t := by
  apply (inflation_le_iff p t t hp ht).mpr
  nlinarith only [mul_nonneg hp ht]

variable {V : Type*}

/-- Any per-added-edge inflation certificates give a one-sided gain bound.
No error radii are paid for the removed edges. -/
theorem gain_lower (p t : V → V → ℝ) (a b x y : V) (R₁ R₂ : ℝ)
    (hpx : 0 ≤ p a x) (hpy : 0 ≤ p b y)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hax : t a x ^ 2 ≤ 2 * p a x * R₁ + R₁^2)
    (hby : t b y ^ 2 ≤ 2 * p b y * R₂ + R₂^2) :
    gain p a b x y - (R₁ + R₂) ≤
      gain (fun i j => ordinary (p i j) (t i j)) a b x y := by
  have h₁ := (inflation_le_iff (p a x) (t a x) R₁ hpx hR₁).mpr hax
  have h₂ := (inflation_le_iff (p b y) (t b y) R₂ hpy hR₂).mpr hby
  have h₃ := inflation_nonneg (p a b) (t a b)
  have h₄ := inflation_nonneg (p x y) (t x y)
  simp only [gain]
  linarith only [h₁,h₂,h₃,h₄]

/-- One-sided star test for ordinary distances using division-free certificates
on the replacement edges in each orientation. The supplied test vertex and a
fourth vertex are witnesses that the input has at least four cities. -/
theorem certified_star_excludes (p t R : V → V → ℝ)
    (hc : ∀ i j, ordinary (p i j) (t i j) = ordinary (p j i) (t j i))
    (hp : ∀ i j, 0 ≤ p i j)
    (hR : ∀ i j, 0 ≤ R i j)
    (hrad : ∀ i j, t i j ^ 2 ≤ 2 * p i j * R i j + (R i j)^2)
    (a b x z : V) (hxa : x ≠ a) (hxb : x ≠ b) (hza : z ≠ a)
    (hzb : z ≠ b) (hzx : z ≠ x)
    (hGain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      R a x + R b y < gain p a b x y ∧ R a y + R b x < gain p a b y x)
    (l : List V) (ht : IsTour a l) (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧
      pathCost (fun i j => ordinary (p i j) (t i j)) a l' a <
      pathCost (fun i j => ordinary (p i j) (t i j)) a l a := by
  let c i j := ordinary (p i j) (t i j)
  apply LocalSpectralMargin.local_star_excludes c c hc a b x z hxa hxb hza hzb hzx _ l ht he
  intro y hya hyb hyx
  obtain ⟨g₁,g₂⟩ := hGain y hya hyb hyx
  have h₁ := gain_lower p t a b x y (R a x) (R b y) (hp a x) (hp b y) (hR a x) (hR b y)
    (hrad a x) (hrad b y)
  have h₂ := gain_lower p t a b y x (R a y) (R b x) (hp a y) (hp b x) (hR a y) (hR b x)
    (hrad a y) (hrad b x)
  simp only [sub_self, abs_zero]
  exact ⟨by linarith only [h₁,g₁], by linarith only [h₂,g₂]⟩

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ordinary table is actual Euclidean length when the retained and tail
displacements are orthogonal. This checks that bridge, rather than postulating
the numerical Pythagorean identity. -/
theorem orthogonal_length (u v : E) (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ = ordinary ‖u‖ ‖v‖ := by
  unfold ordinary
  rw [← Real.sqrt_sq (norm_nonneg (u+v)), norm_add_sq_real u v, h]
  ring_nf

/-- A radius requiring no guessed bound. At zero projected length use the
tail length; otherwise take whichever upper bound is better. -/
noncomputable def automaticRadius (p t : ℝ) : ℝ :=
  if 0 < p then min t (t^2 / (2*p)) else t

theorem automaticRadius_nonneg (p t : ℝ) (ht : 0 ≤ t) :
    0 ≤ automaticRadius p t := by
  unfold automaticRadius
  split
  · exact le_min ht (by positivity)
  · exact ht

theorem automaticRadius_certifies (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    t^2 ≤ 2 * p * automaticRadius p t + (automaticRadius p t)^2 := by
  apply (inflation_le_iff p t _ hp (automaticRadius_nonneg p t ht)).mp
  unfold automaticRadius
  split
  · exact le_min (inflation_le_tail p t hp ht) (inflation_le_ratio p t ‹0 < p›)
  · exact inflation_le_tail p t hp ht

/-- Edge exclusion for genuine ordinary distances of sums of retained and
discarded vertex coordinates. Orthogonality is required only for pairwise
displacements and need not come from a particular eigensolver or basis. -/
theorem orthogonal_star_excludes (retained discarded : V → E) (R : V → V → ℝ)
    (hortho : ∀ i j, ⟪retained i - retained j, discarded i - discarded j⟫_ℝ = 0)
    (hR : ∀ i j, 0 ≤ R i j)
    (hrad : ∀ i j, ‖discarded i - discarded j‖ ^ 2 ≤
      2 * ‖retained i - retained j‖ * R i j + (R i j)^2)
    (a b x z : V) (hxa : x ≠ a) (hxb : x ≠ b) (hza : z ≠ a)
    (hzb : z ≠ b) (hzx : z ≠ x)
    (hGain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      R a x + R b y < gain (fun i j => ‖retained i - retained j‖) a b x y ∧
      R a y + R b x < gain (fun i j => ‖retained i - retained j‖) a b y x)
    (l : List V) (ht : IsTour a l) (he : l.head? = some b ∨ l.getLast? = some b) :
    let c i j := ‖(retained i + discarded i) - (retained j + discarded j)‖
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  let p i j := ‖retained i - retained j‖
  let t i j := ‖discarded i - discarded j‖
  have hc (i j : V) : ordinary (p i j) (t i j) = ordinary (p j i) (t j i) := by
    simp only [p,t,norm_sub_rev (retained j) (retained i),
      norm_sub_rev (discarded j) (discarded i)]
  have hcost : (fun i j => ‖(retained i + discarded i) - (retained j + discarded j)‖) =
      (fun i j => ordinary (p i j) (t i j)) := by
    funext i j
    rw [show (retained i + discarded i) - (retained j + discarded j) =
      (retained i - retained j) + (discarded i - discarded j) by abel]
    exact orthogonal_length _ _ (hortho i j)
  dsimp only
  rw [hcost]
  exact certified_star_excludes p t R hc (fun i j => norm_nonneg (retained i - retained j))
    hR hrad a b x z hxa hxb hza hzb hzx hGain l ht he

#print axioms automaticRadius_certifies
#print axioms orthogonal_star_excludes

#print axioms inflation_le_iff
#print axioms inflation_le_ratio
#print axioms gain_lower
#print axioms certified_star_excludes
#print axioms orthogonal_length

end OrdinaryProjectedExclusion
