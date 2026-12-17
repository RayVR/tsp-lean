import SelectedCutTours
import SelectedCutGeometry

namespace SelectedCutCertificate
open TSPRealTours SelectedCutTours SelectedCutGeometry
variable {V : Type*}

def cost (x p : V → ℝ) (e : V → V → ℝ) (i j : V) :=
  line (x i) (x j) + p i + p j + e i j

/-- A single selected cut suffices; there need not be a global ordering
of the actual distances or a certificate at any other gap. -/
theorem signed_exact (x p : V → ℝ) (e : V → V → ℝ)
    (s : V → Bool) (U g : ℝ) (hg : 0 ≤ g)
    (hl : ∀ i, s i = false → x i ≤ U)
    (hr : ∀ j, s j = true → U+g ≤ x j)
    (he : ∀ i j, e i j = e j i)
    (hmargin : ∀ a b c d, s a = false → s c = false → s b = true → s d = true →
      a ≠ c → b ≠ d → e a c + e b d - e a b - e c d < 2*g)
    (r : V) (l : List V) (ht : IsTour r l) (hleft : s r = false) (hproper : ∃ i, s i = true)
    (ho : ∀ l', IsTour r l' → pathCost (cost x p e) r l r ≤ pathCost (cost x p e) r l' r) :
    crossing s r l r = 2 := by
  refine exactly_two (cost x p e) ?_ s r l ht hleft hproper ?_ ho
  · intro i j
    unfold cost line
    rw [he i j, abs_sub_comm (x i) (x j)]
    ring
  · intro a b c d ha hc hb hd hac hbd
    exact residual_exchange x p e a b c d U g hg (hl a ha) (hl c hc) (hr b hb)
      (hr d hd) (hmargin a b c d ha hc hb hd hac hbd)

/-- Uniform residual criterion; the strict inequality is required. -/
theorem uniform_exact (x p : V → ℝ) (e : V → V → ℝ)
    (s : V → Bool) (U g ε : ℝ) (hg : 0 ≤ g) (hε : 2*ε < g)
    (hl : ∀ i, s i = false → x i ≤ U)
    (hr : ∀ j, s j = true → U+g ≤ x j)
    (he : ∀ i j, e i j = e j i) (hu : ∀ i j, |e i j| ≤ ε)
    (r : V) (l : List V) (ht : IsTour r l) (hleft : s r = false) (hproper : ∃ i, s i = true)
    (ho : ∀ l', IsTour r l' → pathCost (cost x p e) r l r ≤ pathCost (cost x p e) r l' r) :
    crossing s r l r = 2 := by
  refine signed_exact x p e s U g hg hl hr he ?_ r l ht hleft hproper ho
  intro a b c d _ _ _ _ _ _
  linarith only [hε,(abs_le.mp (hu a c)).2,(abs_le.mp (hu b d)).2,
    (abs_le.mp (hu a b)).1,(abs_le.mp (hu c d)).1]

/-- With genuine orthogonal distance restoration, crossing error is
uncharged. Only transverse lengths of within-side pairs need a bound. -/
theorem ordinary_exact (x : V → ℝ) (t : V → V → ℝ)
    (s : V → Bool) (U g τ : ℝ) (hg : 0 ≤ g) (hτ : τ < g)
    (hl : ∀ i, s i = false → x i ≤ U)
    (hr : ∀ j, s j = true → U+g ≤ x j)
    (hsym : ∀ i j, t i j = t j i)
    (htail : ∀ i j, i ≠ j → s i = s j → |t i j| ≤ τ)
    (r : V) (l : List V) (ht : IsTour r l) (hleft : s r = false) (hproper : ∃ i, s i = true)
    (ho : ∀ l', IsTour r l' →
      pathCost (fun i j => OrdinaryProjectedExclusion.ordinary (line (x i) (x j)) (t i j)) r l r ≤
      pathCost (fun i j => OrdinaryProjectedExclusion.ordinary (line (x i) (x j)) (t i j)) r l' r) :
    crossing s r l r = 2 := by
  refine exactly_two _ ?_ s r l ht hleft hproper ?_ ho
  · intro i j
    rw [hsym i j, show line (x i) (x j) = line (x j) (x i) from abs_sub_comm _ _]
  · intro a b c d ha hc hb hd hac hbd
    exact orthogonal_exchange x t a b c d U g τ hg hτ (hl a ha) (hl c hc) (hr b hb) (hr d hd)
      (htail a c hac (ha.trans hc.symm)) (htail b d hbd (hb.trans hd.symm))

/-- Side-specific extrema can certify a cut without enumerating quadruples. -/
theorem extrema_exact (x p : V → ℝ) (e : V → V → ℝ)
    (s : V → Bool) (U g A B C : ℝ) (hg : 0 ≤ g)
    (hl : ∀ i, s i = false → x i ≤ U)
    (hr : ∀ j, s j = true → U+g ≤ x j)
    (he : ∀ i j, e i j = e j i)
    (hA : ∀ i j, i ≠ j → s i = false → s j = false → e i j ≤ A)
    (hB : ∀ i j, i ≠ j → s i = true → s j = true → e i j ≤ B)
    (hC : ∀ i j, s i = false → s j = true → C ≤ e i j)
    (hABC : A+B-2*C < 2*g)
    (r : V) (l : List V) (ht : IsTour r l) (hleft : s r = false) (hproper : ∃ i, s i = true)
    (ho : ∀ l', IsTour r l' → pathCost (cost x p e) r l r ≤ pathCost (cost x p e) r l' r) :
    crossing s r l r = 2 := by
  refine signed_exact x p e s U g hg hl hr he ?_ r l ht hleft hproper ho
  intro a b c d ha hc hb hd hac hbd
  linarith only [hABC,hA a c hac ha hc,hB b d hbd hb hd,hC a b ha hb,hC c d hc hd]

open scoped InnerProductSpace

/-- Geometric form: the axial coordinates need be separated only across
the selected cut. The transverse space has no dimension bound. -/
theorem euclidean_exact {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (x : V → ℝ) (z : V → E)
    (hperp : ∀ i, ⟪u, z i⟫_ℝ = 0)
    (s : V → Bool) (U g τ : ℝ) (hg : 0 ≤ g) (hτ : τ < g)
    (hl : ∀ i, s i = false → x i ≤ U)
    (hr : ∀ j, s j = true → U+g ≤ x j)
    (htail : ∀ i j, i ≠ j → s i = s j → ‖z i - z j‖ ≤ τ)
    (r : V) (l : List V) (ht : IsTour r l) (hleft : s r = false) (hproper : ∃ i, s i = true)
    (ho : let D i j := ‖(x i • u + z i) - (x j • u + z j)‖
      ∀ l', IsTour r l' → pathCost D r l r ≤ pathCost D r l' r) :
    crossing s r l r = 2 := by
  have htable :
      (fun i j => ‖(x i • u + z i) - (x j • u + z j)‖) =
      (fun i j => OrdinaryProjectedExclusion.ordinary (line (x i) (x j)) ‖z i - z j‖) := by
    funext i j
    rw [show (x i • u + z i) - (x j • u + z j) =
        (x i - x j) • u + (z i - z j) by rw [sub_smul]; abel]
    have horth : ⟪(x i - x j) • u, z i - z j⟫_ℝ = 0 := by
      rw [real_inner_smul_left, inner_sub_right, hperp, hperp, sub_self, mul_zero]
    rw [OrdinaryProjectedExclusion.orthogonal_length _ _ horth, norm_smul, hu, mul_one,
      Real.norm_eq_abs]
    rfl
  dsimp only at ho
  rw [htable] at ho
  apply ordinary_exact x (fun i j => ‖z i - z j‖) s U g τ hg hτ hl hr
    (fun i j => norm_sub_rev _ _) _ r l ht hleft hproper ho
  intro i j hij hsame
  simpa only [abs_of_nonneg (norm_nonneg _)] using htail i j hij hsame

#print axioms euclidean_exact
#print axioms signed_exact
#print axioms uniform_exact
#print axioms ordinary_exact
#print axioms extrema_exact
end SelectedCutCertificate
