import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Real.Basic

/-!
# Couplings for labels at path endpoints

Doubly stochastic matrices couple endpoint colors without equal colors on one path.
A second coupling correlates the missing colors of two paths.
-/

namespace BoundaryCoupling
open Finset Matrix
noncomputable section

/-- A coupling gives the two ends of a path different colors. -/
theorem two_stub_coupling (t : Fin 2 → Fin 3 → ℝ)
    (hn : ∀ s i, 0 ≤ t s i)
    (hrow : ∀ s, ∑ i, t s i = 1)
    (hcol : ∀ i, t 0 i + t 1 i ≤ 1) :
    ∃ w : Equiv.Perm (Fin 3) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ = 1) ∧
      (∀ σ, 0 < w σ → σ 0 ≠ σ 1) ∧
      (∀ s : Fin 2, ∀ i, ∑ σ, (if σ s = i then w σ else 0) = t s i) ∧
      (∀ i, ∑ σ, (if σ 2 = i then w σ else 0) = 1 - t 0 i - t 1 i) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun s i =>
    if s = 0 then t 0 i else if s = 1 then t 1 i else 1 - t 0 i - t 1 i
  have hM : M ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro s i
      fin_cases s
      · simpa [M] using hn 0 i
      · simpa [M] using hn 1 i
      · norm_num [M]
        linarith [hcol i]
    · intro s
      fin_cases s
      · simpa [M] using hrow 0
      · simpa [M] using hrow 1
      · have h0 := hrow 0
        have h1 := hrow 1
        norm_num [M, Fin.sum_univ_succ] at h0 h1 ⊢
        linarith
    · intro i
      simp [M, Fin.sum_univ_succ, show (2 : Fin 3) ≠ 1 by decide]

  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hmatrix (s i : Fin 3) :
      (∑ σ, (if σ s = i then w σ else 0)) = M s i := by
    calc
      _ = ∑ σ, (w σ • σ.permMatrix ℝ) s i := by
        apply Finset.sum_congr rfl
        intro σ _
        simp [smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, eq_comm]
      _ = (∑ σ, w σ • σ.permMatrix ℝ) s i := by
        rw [Finset.sum_apply, Finset.sum_apply]
      _ = M s i := congrFun (congrFun hwM s) i
  refine ⟨w, hw0, hw1, ?_, ?_, ?_⟩
  · intro σ _
    intro h
    exact (show (0 : Fin 3) ≠ 1 by decide) (σ.injective h)
  · intro s i
    rw [← show M s i = t s i by fin_cases s <;> simp [M]]
    exact hmatrix s i
  · intro i
    rw [← show M 2 i = 1 - t 0 i - t 1 i by simp [M]]
    exact hmatrix 2 i

private def fiberMass {X K : Type} [Fintype X] [DecidableEq K]
    (w : X → ℝ) (a : X → K) (i : K) : ℝ :=
  ∑ x, if a x = i then w x else 0

private def glueWeight {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] (u : X → ℝ) (v : Y → ℝ) (a : X → K) (b : Y → K)
    (x : X) (y : Y) : ℝ :=
  if a x = b y then
    if fiberMass u a (a x) = 0 then 0 else u x * v y / fiberMass u a (a x)
  else 0

private theorem fiber_nonneg {X K : Type} [Fintype X] [DecidableEq K]
    {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (a : X → K) (i : K) :
    0 ≤ fiberMass u a i := by
  unfold fiberMass
  exact Finset.sum_nonneg fun x _ => by
    by_cases h : a x = i <;> simp [h, hu x]

private theorem fiber_eq_zero_at {X K : Type} [Fintype X] [DecidableEq K]
    {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (a : X → K) (x : X)
    (hz : fiberMass u a (a x) = 0) : u x = 0 := by
  have hle : u x ≤ fiberMass u a (a x) := by
    unfold fiberMass
    have hsingle := Finset.single_le_sum
      (f := fun z => if a z = a x then u z else 0)
      (fun z _ => by by_cases h : a z = a x <;> simp [h, hu z])
      (Finset.mem_univ x)
    simpa using hsingle
  linarith [hu x]

private theorem glue_row {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] {u : X → ℝ} {v : Y → ℝ} {a : X → K} {b : Y → K}
    (hu : ∀ x, 0 ≤ u x)
    (hmass : ∀ i, fiberMass u a i = fiberMass v b i) (x : X) :
    ∑ y, glueWeight u v a b x y = u x := by
  by_cases hz : fiberMass u a (a x) = 0
  · have hux := fiber_eq_zero_at hu a x hz
    simp [glueWeight, hz, hux]
  · have hv : (∑ y, if a x = b y then v y else 0) = fiberMass v b (a x) := by
      unfold fiberMass
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : a x = b y
      · rw [if_pos h, if_pos h.symm]
      · have hr : ¬b y = a x := fun h' => h h'.symm
        rw [if_neg h, if_neg hr]
    unfold glueWeight
    simp only [hz, if_false]
    calc
      (∑ y, if a x = b y then u x * v y / fiberMass u a (a x) else 0) =
          u x * (∑ y, if a x = b y then v y else 0) / fiberMass u a (a x) := by
        simp only [div_eq_mul_inv]
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : a x = b y <;> simp [h]
      _ = u x := by rw [hv, ← hmass]; field_simp

private theorem glue_col {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] {u : X → ℝ} {v : Y → ℝ} {a : X → K} {b : Y → K}
    (hv : ∀ y, 0 ≤ v y)
    (hmass : ∀ i, fiberMass u a i = fiberMass v b i) (y : Y) :
    ∑ x, glueWeight u v a b x y = v y := by
  by_cases hz : fiberMass u a (b y) = 0
  · have hvz : fiberMass v b (b y) = 0 := by rw [← hmass]; exact hz
    have hvy := fiber_eq_zero_at hv b y hvz
    unfold glueWeight
    have hpoint (x : X) :
        (if a x = b y then
            if fiberMass u a (a x) = 0 then 0 else u x * v y / fiberMass u a (a x)
          else 0) = 0 := by
      by_cases h : a x = b y <;> simp [h, hz, hvy]
    simp_rw [hpoint]
    simp [hvy]
  · unfold glueWeight
    have hpoint (x : X) :
        (if a x = b y then
            if fiberMass u a (a x) = 0 then 0 else u x * v y / fiberMass u a (a x)
          else 0) =
        if a x = b y then u x * v y / fiberMass u a (b y) else 0 := by
      by_cases h : a x = b y <;> simp [h, hz]
    simp_rw [hpoint]
    calc
      (∑ x, if a x = b y then u x * v y / fiberMass u a (b y) else 0) =
          (∑ x, if a x = b y then u x else 0) * v y / fiberMass u a (b y) := by
        simp only [div_eq_mul_inv]
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : a x = b y <;> simp [h]
      _ = v y := by
        change fiberMass u a (b y) * v y / fiberMass u a (b y) = v y
        field_simp

private theorem glue_nonneg {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] {u : X → ℝ} {v : Y → ℝ} {a : X → K} {b : Y → K}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (x : X) (y : Y) :
    0 ≤ glueWeight u v a b x y := by
  unfold glueWeight
  split
  · split
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hu x) (hv y)) (fiber_nonneg hu a (a x))
  · exact le_rfl

private theorem glue_positive {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] {u : X → ℝ} {v : Y → ℝ} {a : X → K} {b : Y → K}
    {x : X} {y : Y} (h : 0 < glueWeight u v a b x y) : a x = b y := by
  unfold glueWeight at h
  split at h
  · assumption
  · simp at h

private theorem glue_left_positive {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] {u : X → ℝ} {v : Y → ℝ} {a : X → K} {b : Y → K}
    (hu : ∀ x, 0 ≤ u x) {x : X} {y : Y}
    (h : 0 < glueWeight u v a b x y) : 0 < u x := by
  by_contra hn
  have hz : u x = 0 := le_antisymm (le_of_not_gt hn) (hu x)
  unfold glueWeight at h
  split at h <;> simp [hz] at h

private theorem glue_right_positive {X Y K : Type} [Fintype X] [Fintype Y]
    [DecidableEq K] {u : X → ℝ} {v : Y → ℝ} {a : X → K} {b : Y → K}
    (hv : ∀ y, 0 ≤ v y) {x : X} {y : Y}
    (h : 0 < glueWeight u v a b x y) : 0 < v y := by
  by_contra hn
  have hz : v y = 0 := le_antisymm (le_of_not_gt hn) (hv y)
  unfold glueWeight at h
  split at h <;> simp [hz] at h

abbrev BoundaryIndex :=
  (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) × Equiv.Perm (Fin 3)

/-- The endpoint colors encoded by three coupled permutations. -/
def boundaryColors (z : BoundaryIndex) : Fin 4 → Fin 3 := fun s =>
  if s = 0 then z.1.1 0
  else if s = 1 then z.1.1 1
  else if s = 2 then z.2 0
  else z.2 1

/-- A surjective coupling gives each path two different colors. -/
theorem boundary_coupling (t : Fin 4 → Fin 3 → ℝ)
    (hn : ∀ s i, 0 ≤ t s i)
    (hrow : ∀ s, ∑ i, t s i = 1)
    (hfirst : ∀ i, t 0 i + t 1 i ≤ 1)
    (hsecond : ∀ i, t 2 i + t 3 i ≤ 1)
    (hcover : ∀ i, 1 ≤ ∑ s, t s i) :
    ∃ w : BoundaryIndex → ℝ,
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
      (∀ z, 0 < w z →
        boundaryColors z 0 ≠ boundaryColors z 1 ∧
        boundaryColors z 2 ≠ boundaryColors z 3 ∧
        Function.Surjective (boundaryColors z)) ∧
      ∀ s i, ∑ z, (if boundaryColors z s = i then w z else 0) = t s i := by
  let tA : Fin 2 → Fin 3 → ℝ := fun s i => if s = 0 then t 0 i else t 1 i
  let tB : Fin 2 → Fin 3 → ℝ := fun s i => if s = 0 then t 2 i else t 3 i
  have hnA : ∀ s i, 0 ≤ tA s i := by
    intro s i
    fin_cases s <;> simp [tA, hn]
  have hnB : ∀ s i, 0 ≤ tB s i := by
    intro s i
    fin_cases s <;> simp [tB, hn]
  have hrA : ∀ s, ∑ i, tA s i = 1 := by
    intro s
    fin_cases s
    · simpa [tA] using hrow 0
    · simpa [tA] using hrow 1
  have hrB : ∀ s, ∑ i, tB s i = 1 := by
    intro s
    fin_cases s
    · simpa [tB] using hrow 2
    · simpa [tB] using hrow 3
  have hcA : ∀ i, tA 0 i + tA 1 i ≤ 1 := by simpa [tA] using hfirst
  have hcB : ∀ i, tB 0 i + tB 1 i ≤ 1 := by simpa [tB] using hsecond
  obtain ⟨u, hu0, hu1, _, huEnd, huMiss⟩ := two_stub_coupling tA hnA hrA hcA
  obtain ⟨v, hv0, hv1, _, hvEnd, hvMiss⟩ := two_stub_coupling tB hnB hrB hcB
  let r : Fin 2 → Fin 3 → ℝ := fun s i =>
    if s = 0 then 1 - tA 0 i - tA 1 i else 1 - tB 0 i - tB 1 i
  have hr0 : ∀ s i, 0 ≤ r s i := by
    intro s i
    fin_cases s
    · norm_num [r]
      linarith [hcA i]
    · norm_num [r]
      linarith [hcB i]
  have hr1 : ∀ s, ∑ i, r s i = 1 := by
    intro s
    fin_cases s
    · norm_num [r, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
      rw [hrA 0, hrA 1]
      norm_num
    · norm_num [r, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
      rw [hrB 0, hrB 1]
      norm_num
  have hrc : ∀ i, r 0 i + r 1 i ≤ 1 := by
    intro i
    norm_num [r]
    have hc : 1 ≤ t 0 i + t 1 i + t 2 i + t 3 i := by
      simpa only [Fin.sum_univ_four] using hcover i
    norm_num [tA, tB] at ⊢
    linarith
  obtain ⟨c, hc0, hc1, hcNe, hcEnd, _⟩ := two_stub_coupling r hr0 hr1 hrc
  let d : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → ℝ :=
    glueWeight u c (fun σ => σ 2) (fun τ => τ 0)
  have hucMass (i : Fin 3) : fiberMass u (fun σ => σ 2) i =
      fiberMass c (fun τ => τ 0) i := by
    unfold fiberMass
    rw [huMiss i]
    have hc := (hcEnd 0 i).symm
    simpa [r] using hc
  have hd0 (σ τ : Equiv.Perm (Fin 3)) : 0 ≤ d σ τ := glue_nonneg hu0 hc0 σ τ
  have hdRow (σ : Equiv.Perm (Fin 3)) : ∑ τ, d σ τ = u σ :=
    glue_row hu0 hucMass σ
  have hdCol (τ : Equiv.Perm (Fin 3)) : ∑ σ, d σ τ = c τ :=
    glue_col hc0 hucMass τ
  let e : (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3) → ℝ :=
    glueWeight (fun z => d z.1 z.2) v (fun z => z.2 1) (fun σ => σ 2)
  have hdMiss (i : Fin 3) :
      fiberMass (fun z : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) => d z.1 z.2)
          (fun z => z.2 1) i = fiberMass v (fun σ => σ 2) i := by
    unfold fiberMass
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      (∑ τ, ∑ σ, if τ 1 = i then d σ τ else 0) =
          ∑ τ, if τ 1 = i then c τ else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases h : τ 1 = i <;> simp [h, hdCol]
      _ = r 1 i := hcEnd 1 i
      _ = fiberMass v (fun σ => σ 2) i := by
        unfold fiberMass
        rw [hvMiss]
        simp [r]
  have he0 (z : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))
      (σ : Equiv.Perm (Fin 3)) : 0 ≤ e z σ := glue_nonneg (fun z => hd0 z.1 z.2) hv0 z σ
  have heRow (z : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :
      ∑ σ, e z σ = d z.1 z.2 := glue_row (fun z => hd0 z.1 z.2) hdMiss z
  have heCol (σ : Equiv.Perm (Fin 3)) : ∑ z, e z σ = v σ :=
    glue_col hv0 hdMiss σ
  refine ⟨fun z => e z.1 z.2, ?_, ?_, ?_, ?_⟩
  · intro z
    exact he0 z.1 z.2
  · simp only [Fintype.sum_prod_type]
    calc
      (∑ σ, ∑ τ, ∑ ρ, e (σ, τ) ρ) = ∑ σ, ∑ τ, d σ τ := by
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro τ _
        exact heRow (σ, τ)
      _ = ∑ σ, u σ := by
        apply Finset.sum_congr rfl
        intro σ _
        exact hdRow σ
      _ = 1 := hu1
  · intro z hz
    have hdz : 0 < d z.1.1 z.1.2 :=
      glue_left_positive (fun z => hd0 z.1 z.2) (x := z.1) (y := z.2) hz
    have hvz : 0 < v z.2 := glue_right_positive hv0 hz
    have huz : 0 < u z.1.1 := glue_left_positive hu0 hdz
    have hcz : 0 < c z.1.2 := glue_right_positive hc0 hdz
    have hleft : z.1.1 2 = z.1.2 0 := by
      apply glue_positive (u := u) (v := c)
        (a := fun σ : Equiv.Perm (Fin 3) => σ 2)
        (b := fun τ : Equiv.Perm (Fin 3) => τ 0)
      exact hdz
    have hright : z.1.2 1 = z.2 2 := by
      apply glue_positive
        (u := fun z : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) => d z.1 z.2)
        (v := v) (a := fun z => z.2 1) (b := fun σ => σ 2)
      exact hz
    have hmissing : z.1.1 2 ≠ z.2 2 := by
      rw [hleft, ← hright]
      exact hcNe z.1.2 hcz
    refine ⟨?_, ?_, ?_⟩
    · simp [boundaryColors]
    · simp [boundaryColors]
    · intro i
      by_cases hi : i = z.1.1 0
      · exact ⟨0, by simpa [boundaryColors] using hi.symm⟩
      by_cases hi1 : i = z.1.1 1
      · exact ⟨1, by simpa [boundaryColors] using hi1.symm⟩
      have hi2 : i = z.1.1 2 := by
        have := z.1.1.surjective i
        obtain ⟨j, hj⟩ := this
        fin_cases j <;> simp_all
      have hother : i ≠ z.2 2 := hi2.trans_ne hmissing
      have := z.2.surjective i
      obtain ⟨j, hj⟩ := this
      fin_cases j
      · exact ⟨2, by simpa [boundaryColors] using hj⟩
      · exact ⟨3, by simpa [boundaryColors] using hj⟩
      · exact (hother hj.symm).elim
  · intro s i
    fin_cases s
    · change (∑ z : BoundaryIndex,
          if z.1.1 0 = i then e z.1 z.2 else 0) = t 0 i
      simp only [Fintype.sum_prod_type]
      calc
        (∑ σ, ∑ τ, ∑ ρ, if σ 0 = i then e (σ, τ) ρ else 0) =
            ∑ σ, if σ 0 = i then u σ else 0 := by
          apply Finset.sum_congr rfl
          intro σ _
          by_cases h : σ 0 = i
          · simp only [h, if_true]
            calc
              (∑ τ, ∑ ρ, e (σ, τ) ρ) = ∑ τ, d σ τ := by
                apply Finset.sum_congr rfl
                intro τ _
                exact heRow (σ, τ)
              _ = u σ := hdRow σ
          · simp [h]
        _ = t 0 i := by simpa [tA] using huEnd 0 i
    · change (∑ z : BoundaryIndex,
          if z.1.1 1 = i then e z.1 z.2 else 0) = t 1 i
      simp only [Fintype.sum_prod_type]
      calc
        (∑ σ, ∑ τ, ∑ ρ, if σ 1 = i then e (σ, τ) ρ else 0) =
            ∑ σ, if σ 1 = i then u σ else 0 := by
          apply Finset.sum_congr rfl
          intro σ _
          by_cases h : σ 1 = i
          · simp only [h, if_true]
            calc
              (∑ τ, ∑ ρ, e (σ, τ) ρ) = ∑ τ, d σ τ := by
                apply Finset.sum_congr rfl
                intro τ _
                exact heRow (σ, τ)
              _ = u σ := hdRow σ
          · simp [h]
        _ = t 1 i := by simpa [tA] using huEnd 1 i
    · change (∑ z : BoundaryIndex,
          if z.2 0 = i then e z.1 z.2 else 0) = t 2 i
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        (∑ ρ, ∑ z, if ρ 0 = i then e z ρ else 0) =
            ∑ ρ, if ρ 0 = i then v ρ else 0 := by
          apply Finset.sum_congr rfl
          intro ρ _
          by_cases h : ρ 0 = i <;> simp [h, heCol]
        _ = t 2 i := by simpa [tB] using hvEnd 0 i
    · change (∑ z : BoundaryIndex,
          if z.2 1 = i then e z.1 z.2 else 0) = t 3 i
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        (∑ ρ, ∑ z, if ρ 1 = i then e z ρ else 0) =
            ∑ ρ, if ρ 1 = i then v ρ else 0 := by
          apply Finset.sum_congr rfl
          intro ρ _
          by_cases h : ρ 1 = i <;> simp [h, heCol]
        _ = t 3 i := by simpa [tB] using hvEnd 1 i

#print axioms two_stub_coupling
#print axioms boundary_coupling

end
end BoundaryCoupling
