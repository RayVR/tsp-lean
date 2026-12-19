import UnionCuts
import ArmOrder

/-!
# Four-regular core from strict cuts on block unions

Ordered blocks divide the vertex set `Σ i : I, W i`, with four or more blocks.
A half-integral subtour feasible point has tight suffix cuts on each block.
The cut weight exceeds `2` for each block union with two or more blocks on each side.

Then each inter-block mass between two different blocks is `0` or `1 / 2`.
For each block, four other blocks have inter-block mass `1 / 2`.
If the index set has five blocks, then each pair of different blocks has inter-block mass `1 / 2`.
Each external edge between two different blocks has weight `0` or `1 / 2`.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

section BlockMassHelpers

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Show that the union of two blocks is equal to the union of their singleton block sets. -/
lemma armUnion_pair (i j : I) :
    armUnion W ({i, j} : Finset I) = armUnion W {i} ∪ armUnion W {j} := by
  ext v
  simp [armUnion]

omit [∀ i, DecidableEq (W i)] in
/-- Show that two different blocks are disjoint. -/
lemma disjoint_armUnion_singleton {i j : I} (hij : i ≠ j) :
    Disjoint (armUnion W {i}) (armUnion W {j}) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [armUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- Show that the cross weight between two singleton blocks is equal to `bundleMass`. -/
lemma crossWeight_armUnion_singleton
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i j : I) :
    FractionalCuts.crossWeight x (armUnion W {i}) (armUnion W {j}) = bundleMass x i j := by
  rw [armUnion_singleton, armUnion_singleton]
  unfold FractionalCuts.crossWeight bundleMass
  rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]

/-- Calculate the cut weight of two blocks from the two cuts and the weight between them. -/
lemma cutWeight_armUnion_pair
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hsym : ∀ u v, x u v = x v u) {i j : I} (hij : i ≠ j) :
    FractionalCuts.cutWeight x (armUnion W {i, j}) + 2 * bundleMass x i j =
      FractionalCuts.cutWeight x (armUnion W {i}) +
        FractionalCuts.cutWeight x (armUnion W {j}) := by
  have hdisj : Disjoint (armUnion W {i}) (armUnion W {j}) :=
    disjoint_armUnion_singleton hij
  have hsub := cutWeight_submodularity hsym (armUnion W {i}) (armUnion W {j})
  have hinter : armUnion W {i} ∩ armUnion W {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hdisj
  have hcut_empty : FractionalCuts.cutWeight x (∅ : Finset (Σ k, W k)) = 0 := by
    simp [FractionalCuts.cutWeight, FractionalCuts.crossWeight]
  rw [hinter, hcut_empty, zero_add, ← armUnion_pair, hdisj.sdiff_eq_left,
    hdisj.symm.sdiff_eq_left, crossWeight_armUnion_singleton] at hsub
  linarith

/-- Calculate the cut weight of one block as the sum of its inter-block masses to other blocks. -/
lemma cutWeight_armUnion_singleton_eq_sum
    (x : (Σ i, W i) → (Σ i, W i) → ℝ) (i : I) :
    FractionalCuts.cutWeight x (armUnion W {i}) =
      ∑ j ∈ Finset.univ.erase i, bundleMass x i j := by
  unfold armUnion
  rw [cutWeight_block_set, Finset.sum_singleton]
  have hcompl : ({i} : Finset I)ᶜ = Finset.univ.erase i := by
    ext j
    simp [eq_comm]
  rw [hcompl]

end BlockMassHelpers

section StrictBundles

open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

/-- Show that each inter-block mass between two different blocks is `0` or `1 / 2`. -/
theorem bundleMass_eq_zero_or_half
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard : 4 ≤ Fintype.card I)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    {i j : I} (hij : i ≠ j) :
    bundleMass x i j = 0 ∨ bundleMass x i j = 1 / 2 := by
  have hS_card : ({i, j} : Finset I).card = 2 := Finset.card_pair hij
  have hS2 : 2 ≤ ({i, j} : Finset I).card := by omega
  have hSc2 : 2 ≤ ({i, j} : Finset I)ᶜ.card := by
    have htot := Finset.card_add_card_compl ({i, j} : Finset I)
    omega
  have hcut_pair : 2 < FractionalCuts.cutWeight x (armUnion W {i, j}) :=
    hstrict {i, j} hS2 hSc2
  have hcut_i : FractionalCuts.cutWeight x (armUnion W {i}) = 2 :=
    cutWeight_armUnion_singleton i (ht i)
  have hcut_j : FractionalCuts.cutWeight x (armUnion W {j}) = 2 :=
    cutWeight_armUnion_singleton j (ht j)
  have heq := cutWeight_armUnion_pair hx.symm hij
  rw [hcut_i, hcut_j] at heq
  obtain ⟨k, hk⟩ := bundleMass_half_integral hhalf i j
  have hk_lt_real : (k : ℝ) < 2 := by linarith
  have hk_lt : k < 2 := by exact_mod_cast hk_lt_real
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left
    simp only [Nat.cast_zero] at hk
    linarith
  · right
    simp only [Nat.cast_one] at hk
    linarith

/-- Show that each block has inter-block mass `1 / 2` to four other blocks. -/
theorem card_half_bundleMass_eq_four
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard : 4 ≤ Fintype.card I)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    (i : I) :
    ((Finset.univ.erase i).filter fun j => bundleMass x i j = 1 / 2).card = 4 := by
  have hsum : ∑ j ∈ Finset.univ.erase i, bundleMass x i j = 2 := by
    rw [← cutWeight_armUnion_singleton_eq_sum]
    exact cutWeight_armUnion_singleton i (ht i)
  have hite :
      (∑ j ∈ Finset.univ.erase i, bundleMass x i j) =
        ∑ j ∈ Finset.univ.erase i,
          if bundleMass x i j = 1 / 2 then (1 / 2 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rcases bundleMass_eq_zero_or_half hcard hx ht hhalf hstrict hij with h0 | h12
    · rw [h0]
      norm_num
    · rw [h12]
      simp
  rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_real :
      (((Finset.univ.erase i).filter fun j => bundleMass x i j = 1 / 2).card : ℝ) = 4 := by
    linarith
  exact_mod_cast hcard_real

/-- With five blocks, the weight between each pair of different blocks is `1 / 2`. -/
theorem bundleMass_eq_half_of_card_five
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard5 : Fintype.card I = 5)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    {i j : I} (hij : i ≠ j) :
    bundleMass x i j = 1 / 2 := by
  have hcard4 : 4 ≤ Fintype.card I := by omega
  let N : Finset I := (Finset.univ.erase i).filter fun k => bundleMass x i k = 1 / 2
  have hN_card : N.card = 4 :=
    card_half_bundleMass_eq_four hcard4 hx ht hhalf hstrict i
  have herase_card : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard5]
  have hN_eq : N = Finset.univ.erase i :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hj_mem : j ∈ N := by
    rw [hN_eq]
    exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  exact (Finset.mem_filter.mp hj_mem).2

/-- Show that each external edge between two different blocks has weight `0` or `1 / 2`. -/
theorem external_edge_eq_zero_or_half
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard : 4 ≤ Fintype.card I)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    {i j : I} (hij : i ≠ j) (u : W i) (v : W j) :
    x ⟨i, u⟩ ⟨j, v⟩ = 0 ∨ x ⟨i, u⟩ ⟨j, v⟩ = 1 / 2 := by
  have hle_inner : x ⟨i, u⟩ ⟨j, v⟩ ≤ ∑ v' : W j, x ⟨i, u⟩ ⟨j, v'⟩ :=
    Finset.single_le_sum (fun v' _ => hx.nonneg ⟨i, u⟩ ⟨j, v'⟩) (Finset.mem_univ v)
  have hle_mass : x ⟨i, u⟩ ⟨j, v⟩ ≤ bundleMass x i j :=
    hle_inner.trans (Finset.single_le_sum
      (fun u' _ => Finset.sum_nonneg fun v' _ => hx.nonneg ⟨i, u'⟩ ⟨j, v'⟩) (Finset.mem_univ u))
  have hmass_le : bundleMass x i j ≤ 1 / 2 := by
    rcases bundleMass_eq_zero_or_half hcard hx ht hhalf hstrict hij with h0 | h12
    · linarith
    · linarith
  obtain ⟨k, hk⟩ := hhalf ⟨i, u⟩ ⟨j, v⟩
  have hk_le_real : (k : ℝ) ≤ 1 := by linarith
  have hk_le : k ≤ 1 := by exact_mod_cast hk_le_real
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left
    simp only [Nat.cast_zero] at hk
    linarith
  · right
    simp only [Nat.cast_one] at hk
    linarith

/-- Show the four-regular core theorem for strict cuts on block unions. -/
theorem strict_bundles_four_regular
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard : 4 ≤ Fintype.card I)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S)) :
    (∀ i j : I, i ≠ j → bundleMass x i j = 0 ∨ bundleMass x i j = 1 / 2) ∧
    (∀ i : I, ((Finset.univ.erase i).filter fun j => bundleMass x i j = 1 / 2).card = 4) ∧
    (Fintype.card I = 5 → ∀ i j : I, i ≠ j → bundleMass x i j = 1 / 2) ∧
    (∀ i j : I, i ≠ j → ∀ (u : W i) (v : W j),
      x ⟨i, u⟩ ⟨j, v⟩ = 0 ∨ x ⟨i, u⟩ ⟨j, v⟩ = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact bundleMass_eq_zero_or_half hcard hx ht hhalf hstrict hij
  · intro i
    exact card_half_bundleMass_eq_four hcard hx ht hhalf hstrict i
  · intro hcard5 i j hij
    exact bundleMass_eq_half_of_card_five hcard5 hx ht hhalf hstrict hij
  · intro i j hij u v
    exact external_edge_eq_zero_or_half hcard hx ht hhalf hstrict hij u v

end StrictBundles

#print axioms bundleMass_eq_zero_or_half
#print axioms card_half_bundleMass_eq_four
#print axioms bundleMass_eq_half_of_card_five
#print axioms external_edge_eq_zero_or_half
#print axioms strict_bundles_four_regular

end TightChain
