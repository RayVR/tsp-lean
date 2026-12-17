import RobustTwoOptWitness

open scoped BigOperators
open TSPRealTours
namespace SpectralSwapMargin

variable {V : Type*} [Fintype V] [DecidableEq V]

def unit (a : V) (i : V) : ℝ := if i = a then 1 else 0

def bil (R : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j * u i * v j

def dot (u v : V → ℝ) : ℝ := ∑ i, u i * v i

omit [DecidableEq V] in
theorem bil_add_left (R : V → V → ℝ) (u w v : V → ℝ) :
    bil R (u + w) v = bil R u v + bil R w v := by
  simp only [bil, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem bil_add_right (R : V → V → ℝ) (u v w : V → ℝ) :
    bil R u (v + w) = bil R u v + bil R u w := by
  simp only [bil, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem bil_sub_left (R : V → V → ℝ) (u w v : V → ℝ) :
    bil R (u - w) v = bil R u v - bil R w v := by
  simp only [bil, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq V] in
theorem bil_sub_right (R : V → V → ℝ) (u v w : V → ℝ) :
    bil R u (v - w) = bil R u v - bil R u w := by
  simp only [bil, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem bil_unit (R : V → V → ℝ) (a b : V) : bil R (unit a) (unit b) = R a b := by
  simp [bil, unit, mul_ite]

omit [DecidableEq V] in
theorem bil_symm (R : V → V → ℝ) (hs : ∀ i j, R i j = R j i) (u v : V → ℝ) :
    bil R u v = bil R v u := by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

theorem dot_bil (u v : V → ℝ) :
    dot u v = bil (fun i j => if i = j then 1 else 0) u v := by
  simp [dot, bil, ite_mul]

theorem zero_sum_diff (a b : V) : ∑ i, (unit a - unit b) i = 0 := by
  simp [unit, Pi.sub_apply, Finset.sum_sub_distrib]

def diff (a b : V) : V → ℝ := unit a - unit b

theorem bil_diff (R : V → V → ℝ) (a y x b : V) :
    bil R (diff a y) (diff x b) = R a x - R a b - R y x + R y b := by
  simp only [diff, bil_sub_left, bil_sub_right, bil_unit]
  ring

theorem dot_diff (a y x b : V) :
    dot (diff a y) (diff x b) =
      (if a = x then 1 else 0) - (if a = b then 1 else 0) -
        (if y = x then 1 else 0) + (if y = b then 1 else 0) := by
  rw [dot_bil, bil_diff]

def gain (c : V → V → ℝ) (a b x y : V) : ℝ :=
  c a b + c x y - c a x - c b y

/-- A certificate for the error on any four-distinct-vertex swap. The residual
matrix need not be positive semidefinite; the two quadratic inequalities are
only required on the zero-sum subspace. -/
theorem gain_error (c s R : V → V → ℝ) (p : V → ℝ) (m M : ℝ)
    (hs : ∀ i j, R i j = R j i)
    (hR : ∀ i j, i ≠ j →
      c i j - s i j = p i + p j - 2 * R i j)
    (hRay : ∀ f, (∑ i, f i) = 0 →
      m * dot f f ≤ bil R f f ∧ bil R f f ≤ M * dot f f)
    (a b x y : V) (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) :
    |gain c a b x y - gain s a b x y| ≤ 2 * (M - m) := by
  let u := diff a y
  let v := diff x b
  have huz : ∑ i, u i = 0 := zero_sum_diff a y
  have hvz : ∑ i, v i = 0 := zero_sum_diff x b
  have hpz : ∑ i, (u + v) i = 0 := by
    simp [Pi.add_apply, Finset.sum_add_distrib, huz, hvz]
  have hmz : ∑ i, (u - v) i = 0 := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, huz, hvz]
  have hplus : dot (u + v) (u + v) = 4 := by
    simp [dot_bil, bil_add_left, bil_add_right, bil_diff, u, v,
      hab, hax, hay, hbx, hby, hxy, Ne.symm hab, Ne.symm hax, Ne.symm hay,
      Ne.symm hbx, Ne.symm hby, Ne.symm hxy]
    norm_num
  have hminus : dot (u - v) (u - v) = 4 := by
    simp [dot_bil, bil_sub_left, bil_sub_right, bil_diff, u, v,
      hab, hax, hay, hbx, hby, hxy, Ne.symm hab, Ne.symm hax, Ne.symm hay,
      Ne.symm hbx, Ne.symm hby, Ne.symm hxy]
    norm_num
  have hpolar : bil R (u + v) (u + v) - bil R (u - v) (u - v) =
      4 * bil R u v := by
    simp only [bil_add_left, bil_add_right, bil_sub_left, bil_sub_right,
      bil_symm R hs v u]
    ring
  have hg : gain c a b x y - gain s a b x y = 2 * bil R u v := by
    dsimp [gain, u, v]
    rw [bil_diff, hs y x, hs y b]
    linarith only [hR a b hab, hR x y hxy, hR a x hax, hR b y hby]
  obtain ⟨hpL,hpU⟩ := hRay (u + v) hpz
  obtain ⟨hmL,hmU⟩ := hRay (u - v) hmz
  rw [hplus] at hpL hpU
  rw [hminus] at hmL hmU
  rw [hg, abs_le]
  constructor
  · linarith only [hpolar, hpL, hmU]
  · linarith only [hpolar, hmL, hpU]


/-- An error certificate for the embedding's swap gains excludes the marked
edge from every optimum, including both orientations of its occurrence. -/
theorem star_excludes (c s R : V → V → ℝ) (p : V → ℝ) (m M : ℝ)
    (hc : ∀ i j, c i j = c j i) (hs : ∀ i j, R i j = R j i)
    (hR : ∀ i j, i ≠ j → c i j - s i j = p i + p j - 2 * R i j)
    (hRay : ∀ f, (∑ i, f i) = 0 →
      m * dot f f ≤ bil R f f ∧ bil R f f ≤ M * dot f f)
    (a b x z : V) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      2 * (M - m) < gain s a b x y ∧ 2 * (M - m) < gain s a b y x)
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  have witness (l₀ : List V) (ht₀ : IsTour a l₀) (hhead : l₀.head? = some b) :
      ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l₀ a := by
    obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hhead
    apply RobustTwoOptWitness.starImprovement c hc a b x z hxa hxb hza hzb hzx _ tail ht₀
    intro y hya hyb hyx
    obtain ⟨h₁,h₂⟩ := hgain y hya hyb hyx
    have e₁ := (abs_le.mp (gain_error c s R p m M hs hR hRay
      a b x y hab hxa.symm hya.symm hxb.symm hyb.symm hyx.symm)).1
    have e₂ := (abs_le.mp (gain_error c s R p m M hs hR hRay
      a b y x hab hya.symm hxa.symm hyb.symm hxb.symm hyx)).1
    simp only [gain] at e₁ e₂ h₁ h₂
    constructor
    · linarith only [e₁, h₁]
    · linarith only [e₂, h₂, hc y x]
  rcases he with h | h
  · exact witness l ht h
  · have htr : IsTour a l.reverse := by
      simpa only [IsTour, List.nodup_reverse, List.mem_reverse] using ht
    rw [pathCost_reverse c hc]
    exact witness l.reverse htr (List.head?_reverse.trans h)


noncomputable def raw (c s : V → V → ℝ) (i j : V) : ℝ :=
  -(c i j - s i j) / 2

noncomputable def mean (R : V → V → ℝ) (i : V) : ℝ :=
  (∑ j, R i j) / (Fintype.card V : ℝ)

/-- Double-center the symmetric cost residual and subtract an isotropic
baseline. On zero-sum vectors subtracting μI is the same as subtracting μH.
Symmetry, not metric or Euclidean realizability, is the only weight structure. -/
noncomputable def centered (c s : V → V → ℝ) (μ : ℝ) (i j : V) : ℝ :=
  raw c s i j - mean (raw c s) i - mean (raw c s) j +
    (∑ k, mean (raw c s) k) / (Fintype.card V : ℝ) -
    (if i = j then μ else 0)

omit [DecidableEq V] [Fintype V] in
theorem raw_symm (c s : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (hs : ∀ i j, s i j = s j i) (i j : V) : raw c s i j = raw c s j i := by
  simp only [raw, hc i j, hs i j]

theorem centered_symm (c s : V → V → ℝ) (μ : ℝ)
    (hc : ∀ i j, c i j = c j i) (hs : ∀ i j, s i j = s j i)
    (i j : V) : centered c s μ i j = centered c s μ j i := by
  simp only [centered, raw_symm c s hc hs i j, eq_comm (a := i) (b := j)]
  ring

/-- Substituting the computed double-centered residual gives a certificate in
terms of only the two cost tables and a verified quadratic interval. -/
theorem centered_star_excludes (c s : V → V → ℝ) (μ m M : ℝ)
    (hc : ∀ i j, c i j = c j i) (hs : ∀ i j, s i j = s j i)
    (hRay : ∀ f, (∑ i, f i) = 0 →
      m * dot f f ≤ bil (centered c s μ) f f ∧
      bil (centered c s μ) f f ≤ M * dot f f)
    (a b x z : V) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      2 * (M - m) < gain s a b x y ∧ 2 * (M - m) < gain s a b y x)
    (l : List V) (ht : IsTour a l)
    (he : l.head? = some b ∨ l.getLast? = some b) :
    ∃ l', IsTour a l' ∧ pathCost c a l' a < pathCost c a l a := by
  let p (i : V) := -2 * mean (raw c s) i +
    (∑ k, mean (raw c s) k) / (Fintype.card V : ℝ)
  apply star_excludes c s (centered c s μ) p m M hc
    (centered_symm c s μ hc hs) _ hRay a b x z hab hxa hxb hza hzb hzx hgain l ht he
  intro i j hij
  simp only [p, centered, raw, if_neg hij, sub_zero]
  ring

#print axioms gain_error
#print axioms star_excludes
#print axioms centered_star_excludes
end SpectralSwapMargin
