import SupportCycles
import TourMoments

/-!
# Prescribe the ends of a fractional Hamiltonian path

Give a new vertex only two neighbors. A separator of the new
graph can isolate that vertex. The two neighbors then belong
to the separator. Apply the separator bound to the other components.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem end_cycle (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ)
    (hs : ∀ a b, f a b = f b a)
    (hsep : ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset V,
      (∀ j, (A j).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ d ∈ A j, 0 < f a d) →
      2 * Fintype.card J + ∑ j, (A j).card ≤ Fintype.card V)
    {a b : V} (hab : a ≠ b) :
    ∃ z : Option V → Option V → ℝ, SubtourFeasible z ∧
      (∀ i j, 0 < f i j → z (some i) (some j) = 0) ∧
      ∀ i, i ≠ a → i ≠ b → z none (some i) = 0 := by
  let F : Option V → Option V → ℕ
    | some i, some j => f i j
    | none, some i | some i, none => if i = a ∨ i = b then 0 else 1
    | none, none => 0
  have hn' : 3 ≤ Fintype.card (Option V) := by rw [Fintype.card_option]; omega
  have hs' (i j) : F i j = F j i := by cases i <;> cases j <;> simp [F,hs]
  suffices hg : ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset (Option V),
      (∀ j, (A j).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, 0 < F u v) →
      2 * (Fintype.card J - 1) ≤ Fintype.card (Option V) - ∑ j, (A j).card by
    obtain ⟨z,hz,_,h⟩ := separator_cycle hn' F hs' hg
    exact ⟨z,hz,fun i j => h (some i) (some j),
      fun i hia hib => h none (some i) (by simp [F,hia,hib])⟩
  intro J fj hj A hne hd hp
  classical
  let B j := eraseNone (A j)
  have hd' (i j) (h : i ≠ j) : Disjoint (B i) (B j) :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp (hd i j h) (mem_eraseNone.mp hx) (mem_eraseNone.mp hy)
  let K := univ.filter fun j => (B j).Nonempty
  have hcard : (∑ j, (A j).card) ≤ (∑ j : K, (B j).card) + 1 := by
    have hsub : univ.biUnion A ⊆ insert none ((K.biUnion B).map Function.Embedding.some) := by
      intro x hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      cases x with
      | none => exact mem_insert_self _ _
      | some i =>
        have hi : i ∈ B j := mem_eraseNone.mpr hj
        exact mem_insert_of_mem (mem_map.mpr ⟨i,mem_biUnion.mpr
          ⟨j,mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩⟩,hi⟩,rfl⟩)
    have h := card_le_card hsub
    rw [card_biUnion (fun i _ j _ => hd i j),card_insert_of_not_mem (by simp),
      card_map,card_biUnion (fun i _ j _ => hd' i j),sum_subtype K (fun _ => Iff.rfl)] at h
    exact h
  have hnone (i : J) (hi : i ∉ K) : none ∈ A i := by
    obtain ⟨u,hu⟩ := hne i
    cases u with
    | none => exact hu
    | some x => exact (hi (mem_filter.mpr ⟨mem_univ _,⟨x,mem_eraseNone.mpr hu⟩⟩)).elim
  have hk : Fintype.card J ≤ Fintype.card K + 1 := by
    have h : (univ \ K).card ≤ 1 := card_le_one.mpr fun i hi j hj => by
      by_contra hn
      exact disjoint_left.mp (hd i j hn) (hnone i (mem_sdiff.mp hi).2)
        (hnone j (mem_sdiff.mp hj).2)
    rw [card_univ_diff] at h
    rw [Fintype.card_coe]
    omega
  rw [Fintype.card_option]
  by_cases hk' : 2 ≤ Fintype.card K
  · have h := hsep K hk' (fun j => B j) (fun j => (mem_filter.mp j.property).2)
      (fun i j hij => hd' i j (fun he => hij (Subtype.ext he)))
      (fun i j hij _ hx _ hy => hp i j (fun he => hij (Subtype.ext he))
        _ (mem_eraseNone.mp hx) _ (mem_eraseNone.mp hy))
    change 2 * Fintype.card K + (∑ j : K, (B j).card) ≤ Fintype.card V at h
    omega
  have hj' : Fintype.card J = 2 := by omega
  have hk1 : K.card = 1 := by rw [← Fintype.card_coe]; omega
  obtain ⟨j,hjK⟩ := card_eq_one.mp hk1
  obtain ⟨i,hij⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
  have hi := hnone i (by simp [hjK,hij])
  have hsub : B j ⊆ univ \ {a,b} := by
    intro v hv
    have h := hp i j hij none hi (some v) (mem_eraseNone.mp hv)
    refine mem_sdiff.mpr ⟨mem_univ _,fun hv' => ?_⟩
    have he : v = a ∨ v = b := by simpa using hv'
    simp [F,he] at h
  have h := card_le_card hsub
  rw [card_univ_diff,card_pair hab] at h
  rw [← sum_subtype K (fun _ => Iff.rfl) (fun l => (B l).card),hjK,sum_singleton] at hcard
  omega

/-- A cut with two vertices bounds their edge by one. -/
theorem subtour_edge_le_one (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ}
    (hx : SubtourFeasible x) {i j : V} (hij : i ≠ j) : x i j ≤ 1 := by
  have hp : ({i,j} : Finset V) ≠ univ := by
    intro h
    have := congrArg card h
    rw [card_pair hij,card_univ] at this
    omega
  have hc := hx.subtour {i,j} (by simp) hp
  rw [TourMoments.cut_pair hx hij] at hc
  linarith

/-- The separator bound for two-tough graphs permits each pair of ends.
The closing edge has weight one. All other edges have price zero. -/
theorem separator_path (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ)
    (hs : ∀ a b, f a b = f b a)
    (hsep : ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset V,
      (∀ j, (A j).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ d ∈ A j, 0 < f a d) →
      2 * Fintype.card J + ∑ j, (A j).card ≤ Fintype.card V)
    {a b : V} (hab : a ≠ b) :
    ∃ x, SubtourFeasible x ∧ x a b = 1 ∧ ∀ i j, 0 < f i j → x i j = edgeInd a b i j := by
  obtain ⟨z,hz,hz0,hz1⟩ := end_cycle hn f hs hsep hab
  have hend (i : V) : z none (some i) ≤ 1 :=
    subtour_edge_le_one (by rw [Fintype.card_option]; omega) hz (by simp)
  have hsum : z none (some a) + z none (some b) = 2 := by
    have hs := hz.row_sum none
    rw [Fintype.sum_option,hz.diag_zero,zero_add] at hs
    have h := sum_subset (f := fun i => z none (some i)) (subset_univ {a,b}) (by
      intro i _ hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      exact hz1 i hi.1 hi.2)
    rw [sum_pair hab] at h
    exact h.trans hs
  let x i j := z (some i) (some j) + edgeInd a b i j
  have hsy (i j) : x i j = x j i := by
    unfold x
    rw [hz.symm,edgeInd_symm]
  have hdiag (i) : x i i = 0 := by simp [x,hz.diag_zero,edgeInd_diag_zero hab]
  have hrow (i) : ∑ j, x i j = 2 := by
    have hzrow := hz.row_sum (some i)
    rw [Fintype.sum_option,hz.symm (some i) none] at hzrow
    simp only [x,sum_add_distrib,sum_edgeInd]
    by_cases hia : i = a
    · subst i
      simp [hab]
      linarith [hend a,hend b]
    by_cases hib : i = b
    · subst i
      simp [Ne.symm hab]
      linarith [hend a,hend b]
    simpa [hia,hib,hz1 i hia hib] using hzrow
  have hc (A : Finset V) (hne : A.Nonempty) (ha : a ∉ A) : 2 ≤ cutWeight x A := by
    have hp : A.image some ≠ univ := fun h => by
      have hh : none ∈ A.image some := h.symm ▸ mem_univ _
      simp at hh
    have h := hz.subtour _ (hne.image some) hp
    rw [cutWeight_eq_two_mul_card_sub hz.row_sum,card_image_of_injective _
      (Option.some_injective V)] at h
    rw [cutWeight_eq_two_mul_card_sub hrow]
    have heq : crossWeight z (A.image some) (A.image some) = crossWeight x A A := by
      unfold crossWeight
      simp_rw [sum_image (Option.some_injective V).injOn]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      simp [x,edgeInd,hia,hja]
    rwa [heq] at h
  have hx : SubtourFeasible x := by
    refine ⟨hsy,hdiag,fun i j => add_nonneg (hz.nonneg _ _) (edgeInd_nonneg _ _ _ _),?_,?_⟩
    · intro i
      unfold degree
      rw [cutWeight_eq_two_mul_card_sub hrow]
      simp [crossWeight,hdiag]
    intro A hne hp
    by_cases ha : a ∈ A
    · have hn : ¬ univ ⊆ A := fun h => hp (Subset.antisymm (subset_univ _) h)
      obtain ⟨i,_,hi⟩ := not_subset.mp hn
      rw [← cutWeight_compl hsy]
      exact hc _ ⟨i,mem_compl.mpr hi⟩ (by simpa)
    exact hc A hne ha
  refine ⟨x,hx,(subtour_edge_le_one hn hx hab).antisymm ?_,fun i j h => by simp [x,hz0 i j h]⟩
  simpa [x,edgeInd,hab] using hz.nonneg (some a) (some b)

/-- The removal of an edge of weight one keeps all entries nonnegative. -/
theorem edgeInd_le_of_one {x : V → V → ℝ} (hx : SubtourFeasible x)
    {a b : V} (hab : a ≠ b) (h : x a b = 1) (i j : V) :
    edgeInd a b i j ≤ x i j := by
  by_cases hij : i = a ∧ j = b
  · rw [hij.1,hij.2,h]
    simp [edgeInd,hab]
  by_cases hji : i = b ∧ j = a
  · rw [hji.1,hji.2,hx.symm b a,h]
    simp [edgeInd,hab]
  simp [edgeInd,hij,hji,hx.nonneg i j]

#print axioms separator_path
end
end HalfCuts
