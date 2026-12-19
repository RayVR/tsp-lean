import TwoLegShore
import FourLegCuts

/-!
# Affine interpolation on four tight legs

A subtour point `x` and a candidate point `y` have tight suffix cuts on four ordered blocks.
The candidate `y` has a pair of different blocks with bundle mass `1` or more.
An affine combination of `x` and `y` keeps symmetry, zero diagonal, row sum `2`, and all tight suffix cuts.
It keeps the objective not more than the objective of `x` and makes one pair cut equal to `2`.
If the three bundles from block `0` in `y` are half-integral, one of them has mass `1` or more.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

/-- Give the affine combination `(1 - t) * x + t * y` of two edge weight functions. -/
noncomputable def affinePoint {V : Type*} (x y : V → V → ℝ) (t : ℝ) (u v : V) : ℝ :=
  (1 - t) * x u v + t * y u v

/-- Show that an affine combination of two symmetric functions is symmetric. -/
lemma affinePoint_symm {V : Type*} {x y : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u) (hy : ∀ u v, y u v = y v u) (t : ℝ) (u v : V) :
    affinePoint x y t u v = affinePoint x y t v u := by
  simp [affinePoint, hx u v, hy u v]

/-- Show that an affine combination of two zero-diagonal functions has zero diagonal. -/
lemma affinePoint_diag_zero {V : Type*} {x y : V → V → ℝ}
    (hx : ∀ u, x u u = 0) (hy : ∀ u, y u u = 0) (t : ℝ) (u : V) :
    affinePoint x y t u u = 0 := by
  simp [affinePoint, hx u, hy u]

/-- Show that a convex combination of two nonnegative functions is nonnegative. -/
lemma affinePoint_nonneg {V : Type*} {x y : V → V → ℝ}
    (hx : ∀ u v, 0 ≤ x u v) (hy : ∀ u v, 0 ≤ y u v)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : V) :
    0 ≤ affinePoint x y t u v :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hx u v)) (mul_nonneg ht0 (hy u v))

/-- Show that an affine combination keeps row sum `2`. -/
lemma affinePoint_row_sum {V : Type*} [Fintype V] {x y : V → V → ℝ}
    (hx : ∀ u, ∑ v, x u v = 2) (hy : ∀ u, ∑ v, y u v = 2) (t : ℝ) (u : V) :
    ∑ v, affinePoint x y t u v = 2 := by
  unfold affinePoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx u, hy u]
  ring

/-- Calculate the cross weight of an affine combination. -/
lemma crossWeight_affinePoint {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V → V → ℝ) (t : ℝ) (A B : Finset V) :
    crossWeight (affinePoint x y t) A B =
      (1 - t) * crossWeight x A B + t * crossWeight y A B := by
  unfold crossWeight affinePoint
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Calculate the cut weight of an affine combination. -/
lemma cutWeight_affinePoint {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V → V → ℝ) (t : ℝ) (U : Finset V) :
    cutWeight (affinePoint x y t) U = (1 - t) * cutWeight x U + t * cutWeight y U :=
  crossWeight_affinePoint x y t U Uᶜ

/-- Calculate the Held-Karp objective of an affine combination. -/
lemma objective_affinePoint {V : Type*} [Fintype V] [DecidableEq V]
    (c x y : V → V → ℝ) (t : ℝ) :
    objective c (affinePoint x y t) = (1 - t) * objective c x + t * objective c y := by
  unfold objective affinePoint
  have hsum :
      (∑ u : V, ∑ v : V, c u v * ((1 - t) * x u v + t * y u v)) =
        (1 - t) * (∑ u : V, ∑ v : V, c u v * x u v) +
          t * (∑ u : V, ∑ v : V, c u v * y u v) := by
    have hterm : ∀ u v : V,
        c u v * ((1 - t) * x u v + t * y u v) =
          (1 - t) * (c u v * x u v) + t * (c u v * y u v) := fun u v => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- Calculate the bundle mass of an affine combination. -/
lemma bundleMass_affinePoint {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    (x y : (Σ i, W i) → (Σ i, W i) → ℝ) (t : ℝ) (i j : Fin 4) :
    bundleMass (affinePoint x y t) i j =
      (1 - t) * bundleMass x i j + t * bundleMass y i j := by
  unfold bundleMass affinePoint
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Show that tight suffix cuts on each ordered block make each full block cut equal to `2`. -/
lemma block_cutWeight_of_suffix_tight
    {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (ht : ∀ i (w : W i), cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (i : Fin 4) : cutWeight x (block i) = 2 := by
  exact cutWeight_image_of_tight_suffix (Sigma.mk i : W i → Σ k, W k) (ht i)

private lemma crossWeight_block_eq_bundleMass {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i j : Fin 4) :
    crossWeight x (block i) (block j) = bundleMass x i j := by
  unfold crossWeight bundleMass block
  rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]

/-- Calculate the cut weight of the union of two different blocks from their cut weights and bundle mass. -/
theorem cutWeight_block_union {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hsym : ∀ u v, x u v = x v u)
    {i j : Fin 4} (hij : i ≠ j) :
    cutWeight x (block i ∪ block j) + 2 * bundleMass x i j =
      cutWeight x (block i) + cutWeight x (block j) := by
  have hdisj := disjoint_block (W := W) hij
  rw [← crossWeight_block_eq_bundleMass]
  exact (cutWeight_union_of_disjoint hsym hdisj).symm

/-- Show that a subtour point with tight block cuts has bundle mass `1` or less between different blocks. -/
theorem bundleMass_le_one_of_subtour
    {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : SubtourFeasible x)
    (hblock : ∀ k : Fin 4, cutWeight x (block k) = 2)
    {i j : Fin 4} (hij : i ≠ j) :
    bundleMass x i j ≤ 1 := by
  obtain ⟨u⟩ := block_nonempty_of_cutWeight_eq_two (hblock i)
  have hne : (block (W := W) i ∪ block j).Nonempty :=
    ⟨⟨i, u⟩, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)⟩
  have hexk : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hki, hkj⟩ := hexk
  obtain ⟨w⟩ := block_nonempty_of_cutWeight_eq_two (hblock k)
  have huniv : block (W := W) i ∪ block j ≠ Finset.univ := by
    intro h
    have hmem : (⟨k, w⟩ : Σ m, W m) ∈ block (W := W) i ∪ block j := by
      rw [h]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hm⟩
      exact hki (congrArg Sigma.fst hm).symm
    · rcases Finset.mem_image.mp h2 with ⟨_, _, hm⟩
      exact hkj (congrArg Sigma.fst hm).symm
  have hsub := hx.subtour (block i ∪ block j) hne huniv
  have hunion := cutWeight_block_union hx.symm hij
  linarith [hblock i, hblock j]

/-- Show that half-integral bundles on tight block `0` give a pair with bundle mass `1` or more. -/
theorem exists_heavy_bundle_of_half_integral
    {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {y : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hblock0 : cutWeight y (block 0) = 2)
    (hhalf : ∀ j : Fin 4, j ≠ 0 → ∃ k : ℕ, 2 * bundleMass y 0 j = (k : ℝ)) :
    ∃ i j : Fin 4, i ≠ j ∧ 1 ≤ bundleMass y i j := by
  have hb0 : block (W := W) 0 =
      Finset.univ.filter fun p : Σ k, W k => p.1 ∈ ({(0 : Fin 4)} : Finset (Fin 4)) := by
    ext p
    simp only [mem_block_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hsum : bundleMass y 0 1 + bundleMass y 0 2 + bundleMass y 0 3 = 2 := by
    rw [hb0, cutWeight_block_set, Finset.sum_singleton] at hblock0
    have hc : ({(0 : Fin 4)} : Finset (Fin 4))ᶜ = {1, 2, 3} := by decide
    rw [hc] at hblock0
    simpa [add_assoc] using hblock0
  obtain ⟨k1, hk1⟩ := hhalf 1 (by decide)
  obtain ⟨k2, hk2⟩ := hhalf 2 (by decide)
  obtain ⟨k3, hk3⟩ := hhalf 3 (by decide)
  have hksum_real : ((k1 + k2 + k3 : ℕ) : ℝ) = (4 : ℕ) := by
    push_cast
    linarith
  have hksum : k1 + k2 + k3 = 4 := by exact_mod_cast hksum_real
  by_cases h1 : 2 ≤ k1
  · refine ⟨0, 1, by decide, ?_⟩
    have h1r : (2 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast h1
    linarith
  · by_cases h2 : 2 ≤ k2
    · refine ⟨0, 2, by decide, ?_⟩
      have h2r : (2 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast h2
      linarith
    · have h3 : 2 ≤ k3 := by omega
      refine ⟨0, 3, by decide, ?_⟩
      have h3r : (2 : ℝ) ≤ (k3 : ℝ) := by exact_mod_cast h3
      linarith

/-- Combine a subtour point `x` and a candidate `y` that has a bundle mass of `1` or more.
The result keeps all tight suffix cuts, has one tight pair cut, and has objective not more than `objective c x`. -/
theorem four_affine_interpolate
    {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {c x y : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : SubtourFeasible x)
    (htx : ∀ i (w : W i), cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_diag : ∀ u, y u u = 0)
    (hy_row : ∀ u, ∑ v, y u v = 2)
    (hty : ∀ i (w : W i), cutWeight y
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hcost : objective c y ≤ objective c x)
    (hheavy : ∃ i j : Fin 4, i ≠ j ∧ 1 ≤ bundleMass y i j) :
    ∃ z : (Σ i, W i) → (Σ i, W i) → ℝ,
      (∀ u v, z u v = z v u) ∧
      (∀ u v, 0 ≤ z u v) ∧
      (∀ u, z u u = 0) ∧
      (∀ u, ∑ v, z u v = 2) ∧
      (∀ i (w : W i), cutWeight z
        ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) ∧
      objective c z ≤ objective c x ∧
      (∃ i j : Fin 4, i ≠ j ∧ cutWeight z (block i ∪ block j) = 2) := by
  obtain ⟨i, j, hij, hyij⟩ := hheavy
  have hbx : ∀ k : Fin 4, cutWeight x (block k) = 2 := block_cutWeight_of_suffix_tight htx
  have hxij : bundleMass x i j ≤ 1 := bundleMass_le_one_of_subtour hx hbx hij
  let t : ℝ :=
    if bundleMass x i j = 1 then 0
    else (1 - bundleMass x i j) / (bundleMass y i j - bundleMass x i j)
  have ht0 : 0 ≤ t := by
    by_cases h1 : bundleMass x i j = 1
    · simp [t, h1]
    · simp only [t, h1, ↓reduceIte]
      have hxlt : bundleMass x i j < 1 := lt_of_le_of_ne hxij h1
      exact div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
    by_cases h1 : bundleMass x i j = 1
    · simp [t, h1]
    · simp only [t, h1, ↓reduceIte]
      have hxlt : bundleMass x i j < 1 := lt_of_le_of_ne hxij h1
      have hden : 0 < bundleMass y i j - bundleMass x i j := by linarith
      exact (div_le_one hden).mpr (by linarith)
  have hmass_eq : (1 - t) * bundleMass x i j + t * bundleMass y i j = 1 := by
    by_cases h1 : bundleMass x i j = 1
    · simp [t, h1]
    · simp only [t, h1, ↓reduceIte]
      have hxlt : bundleMass x i j < 1 := lt_of_le_of_ne hxij h1
      have hden : bundleMass y i j - bundleMass x i j ≠ 0 := by linarith
      field_simp [hden]
      ring
  let z := affinePoint x y t
  have hz_symm : ∀ u v, z u v = z v u := affinePoint_symm hx.symm hy_symm t
  have htz : ∀ k (w : W k), cutWeight z
      ((Finset.univ.filter fun s : W k => w ≤ s).image (Sigma.mk k : W k → Σ m, W m)) = 2 := by
    intro k w
    rw [cutWeight_affinePoint, htx k w, hty k w]
    ring
  refine ⟨z, hz_symm, affinePoint_nonneg hx.nonneg hy_nonneg ht0 ht1,
    affinePoint_diag_zero hx.diag_zero hy_diag t,
    affinePoint_row_sum hx.row_sum hy_row t, htz, ?_, ?_⟩
  · rw [objective_affinePoint]
    have hmul : t * objective c y ≤ t * objective c x := mul_le_mul_of_nonneg_left hcost ht0
    linarith
  · refine ⟨i, j, hij, ?_⟩
    have hbi : cutWeight z (block i) = 2 := block_cutWeight_of_suffix_tight htz i
    have hbj : cutWeight z (block j) = 2 := block_cutWeight_of_suffix_tight htz j
    have hbm : bundleMass z i j = 1 := by
      rw [bundleMass_affinePoint]
      exact hmass_eq
    have hunion := cutWeight_block_union hz_symm hij
    linarith

/-- Combine a subtour point `x` and a half-integral candidate `y` to give a point with one tight pair cut.
The result keeps all tight suffix cuts and has objective not more than `objective c x`. -/
theorem four_affine_interpolate_of_half_integral
    {W : Fin 4 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {c x y : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : SubtourFeasible x)
    (htx : ∀ i (w : W i), cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hy_symm : ∀ u v, y u v = y v u)
    (hy_nonneg : ∀ u v, 0 ≤ y u v)
    (hy_diag : ∀ u, y u u = 0)
    (hy_row : ∀ u, ∑ v, y u v = 2)
    (hty : ∀ i (w : W i), cutWeight y
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hcost : objective c y ≤ objective c x)
    (hhalf : ∀ j : Fin 4, j ≠ 0 → ∃ k : ℕ, 2 * bundleMass y 0 j = (k : ℝ)) :
    ∃ z : (Σ i, W i) → (Σ i, W i) → ℝ,
      (∀ u v, z u v = z v u) ∧
      (∀ u v, 0 ≤ z u v) ∧
      (∀ u, z u u = 0) ∧
      (∀ u, ∑ v, z u v = 2) ∧
      (∀ i (w : W i), cutWeight z
        ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) ∧
      objective c z ≤ objective c x ∧
      (∃ i j : Fin 4, i ≠ j ∧ cutWeight z (block i ∪ block j) = 2) :=
  four_affine_interpolate hx htx hy_symm hy_nonneg hy_diag hy_row hty hcost
    (exists_heavy_bundle_of_half_integral (block_cutWeight_of_suffix_tight hty 0) hhalf)

#print axioms cutWeight_block_union
#print axioms bundleMass_le_one_of_subtour
#print axioms exists_heavy_bundle_of_half_integral
#print axioms four_affine_interpolate
#print axioms four_affine_interpolate_of_half_integral

end TightChain
