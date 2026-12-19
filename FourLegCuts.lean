import LegCuts
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge weights between ordered blocks

The cut of a union of blocks is the sum of the weights between the two groups.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

/-- Give the vertex set of block `i` in `Σ k : I, W k`. -/
def block {I : Type} [DecidableEq I] {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (i : I) : Finset (Σ k, W k) :=
  Finset.univ.image (Sigma.mk i : W i → Σ k, W k)

/-- Give the total edge weight between block `i` and block `j`. -/
noncomputable def bundleMass {I : Type} {W : I → Type} [∀ i, Fintype (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i j : I) : ℝ :=
  ∑ u : W i, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩

lemma mem_block_iff {I : Type} [DecidableEq I] {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (r : I) (p : Σ m, W m) :
    p ∈ block (W := W) r ↔ p.1 = r := by
  rcases p with ⟨m, v⟩
  simp only [block, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, h⟩
    exact (congrArg Sigma.fst h).symm
  · rintro rfl
    exact ⟨v, rfl⟩

lemma disjoint_block {I : Type} [DecidableEq I] {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {i j : I} (hij : i ≠ j) :
    Disjoint (block (W := W) i) (block (W := W) j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  exact hij (((mem_block_iff i p).mp hpi).symm.trans ((mem_block_iff j p).mp hpj))

/-- Calculate the cut weight of a union of blocks as a sum of bundle masses. -/
lemma cutWeight_block_set {I : Type} [Fintype I] [DecidableEq I] {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (S : Finset I) :
    cutWeight x (Finset.univ.filter fun p : Σ k, W k => p.1 ∈ S) =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, bundleMass x i j := by
  have hcompl :
      (Finset.univ.filter fun p : Σ k, W k => p.1 ∈ S)ᶜ =
        Finset.univ.filter fun p : Σ k, W k => p.1 ∈ Sᶜ := by
    ext p
    simp
  unfold cutWeight crossWeight
  rw [hcompl, sum_filter]
  simp_rw [sum_filter]
  rw [Fintype.sum_sigma]
  have hinner : ∀ i : I,
      (∑ u : W i, if i ∈ S then
          ∑ q : Σ k, W k, if q.1 ∈ Sᶜ then x ⟨i, u⟩ q else 0
        else 0) =
        if i ∈ S then ∑ j ∈ Sᶜ, bundleMass x i j else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hq : ∀ u : W i,
          (∑ q : Σ k, W k, if q.1 ∈ Sᶜ then x ⟨i, u⟩ q else 0) =
            ∑ j ∈ Sᶜ, ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩ := by
        intro u
        rw [Fintype.sum_sigma]
        have hj : ∀ j : I,
            (∑ v : W j, if j ∈ Sᶜ then x ⟨i, u⟩ ⟨j, v⟩ else 0) =
              if j ∈ Sᶜ then ∑ v : W j, x ⟨i, u⟩ ⟨j, v⟩ else 0 := by
          intro j
          by_cases h : j ∈ Sᶜ <;> simp [h]
        simp_rw [hj]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp_rw [hq]
      rw [Finset.sum_comm]
      rfl
    · simp [hi]
  simp_rw [hinner]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- A block with cut weight `2` is nonempty. -/
lemma block_nonempty_of_cutWeight_eq_two {I : Type} [Fintype I] [DecidableEq I] {W : I → Type} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] {x : (Σ i, W i) → (Σ i, W i) → ℝ} {i : I}
    (h : cutWeight x (block i) = 2) : Nonempty (W i) := by
  by_contra hempty
  haveI : IsEmpty (W i) := not_nonempty_iff.mp hempty
  have h0 : block (W := W) i = ∅ := by
    ext p
    simp only [block, mem_image, mem_univ, true_and, not_mem_empty, iff_false]
    rintro ⟨u, _⟩
    exact isEmptyElim u
  rw [h0] at h
  simp [cutWeight, crossWeight] at h

end TightChain
