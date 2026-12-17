import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max

/-!
# Two-Boundary Tree Rebalance

This file proves the two-boundary rebalance theorem for binary split systems.
Each cluster in the binary hierarchy is the complement of a maximum of two disjoint sides.
The depth bound is `3 * L` for one-boundary clusters with a maximum of `2 ^ L` elements.
The depth bound is `3 * L + 2` for two-boundary clusters with a maximum of `2 ^ L` elements.
This file also proves the centroid property and the median property from a binary split axiom and
from a binary leaf tree.
-/

namespace TreeBalance

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Three subsets partition the ground set when they are pairwise disjoint and cover `univ`. -/
def IsPartition3 (U V' W : Finset V) : Prop :=
  Disjoint U V' ∧ Disjoint U W ∧ Disjoint V' W ∧ U ∪ V' ∪ W = Finset.univ

lemma IsPartition3.symm12 {U V' W : Finset V} (h : IsPartition3 U V' W) :
    IsPartition3 V' U W := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  rw [Finset.union_comm V' U]
  exact h.2.2.2

lemma IsPartition3.symm23 {U V' W : Finset V} (h : IsPartition3 U V' W) :
    IsPartition3 U W V' := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  rw [Finset.union_assoc, Finset.union_comm W V', ← Finset.union_assoc]
  exact h.2.2.2

lemma IsPartition3.symm13 {U V' W : Finset V} (h : IsPartition3 U V' W) :
    IsPartition3 W V' U :=
  h.symm12.symm23.symm12

lemma IsPartition3.mem_cases {U V' W : Finset V} (h : IsPartition3 U V' W) (x : V) :
    x ∈ U ∨ x ∈ V' ∨ x ∈ W := by
  have hx : x ∈ U ∪ V' ∪ W := by
    rw [h.2.2.2]
    exact Finset.mem_univ x
  simp only [Finset.mem_union] at hx
  rcases hx with (hU | hV) | hW
  · exact Or.inl hU
  · exact Or.inr (Or.inl hV)
  · exact Or.inr (Or.inr hW)

lemma IsPartition3.union_left_eq_compl {U V' W : Finset V} (h : IsPartition3 U V' W) :
    U ∪ V' = Wᶜ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_compl]
  constructor
  · rintro (hx | hx) hxW
    · exact Finset.disjoint_left.mp h.2.1 hx hxW
    · exact Finset.disjoint_left.mp h.2.2.1 hx hxW
  · intro hxW
    rcases h.mem_cases x with hxU | hxV | hxW'
    · exact Or.inl hxU
    · exact Or.inr hxV
    · exact absurd hxW' hxW

lemma IsPartition3.union_right_eq_compl {U V' W : Finset V} (h : IsPartition3 U V' W) :
    V' ∪ W = Uᶜ := by
  simpa [Finset.union_comm] using h.symm13.union_left_eq_compl

lemma IsPartition3.inter_split_first {U V' W P : Finset V} (h : IsPartition3 U V' W) :
    P ∩ U ∪ P ∩ (V' ∪ W) = P := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨hxP, _⟩ | ⟨hxP, _⟩)
    · exact hxP
    · exact hxP
  · intro hxP
    rcases h.mem_cases x with hxU | hxV | hxW
    · exact Or.inl ⟨hxP, hxU⟩
    · exact Or.inr ⟨hxP, Or.inl hxV⟩
    · exact Or.inr ⟨hxP, Or.inr hxW⟩

lemma IsPartition3.inter_disjoint_first {U V' W P : Finset V} (h : IsPartition3 U V' W) :
    Disjoint (P ∩ U) (P ∩ (V' ∪ W)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_inter, Finset.mem_union] at hx1 hx2
  rcases hx2.2 with hxV | hxW
  · exact Finset.disjoint_left.mp h.1 hx1.2 hxV
  · exact Finset.disjoint_left.mp h.2.1 hx1.2 hxW

private lemma disjoint_compl_right_of_subset {A B : Finset V} (h : A ⊆ B) :
    Disjoint A Bᶜ :=
  Finset.disjoint_left.mpr fun _ hxA hxBc => Finset.mem_compl.mp hxBc (h hxA)

private lemma subset_compl_of_disjoint {A B : Finset V} (h : Disjoint A B) :
    A ⊆ Bᶜ :=
  fun _ hxA => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hxA)

/-- A subset is a two-boundary cluster when it is the complement of two disjoint sides in `F`. -/
def IsTwoBoundary (F : Finset (Finset V)) (P : Finset V) : Prop :=
  ∃ A B, A ∈ F ∧ B ∈ F ∧ Disjoint A B ∧ P = (A ∪ B)ᶜ

/-- A binary hierarchy on `P` with maximum depth `h` and two-boundary clusters. -/
inductive BalHierarchy (F : Finset (Finset V)) : ℕ → Finset V → Prop
  | leaf {h : ℕ} {P : Finset V} :
      P.card = 1 → IsTwoBoundary F P → BalHierarchy F h P
  | split {h : ℕ} {P Q R : Finset V} :
      IsTwoBoundary F P →
      Q.Nonempty → R.Nonempty →
      Disjoint Q R → Q ∪ R = P →
      BalHierarchy F h Q → BalHierarchy F h R →
      BalHierarchy F (h + 1) P

lemma BalHierarchy.mono {F : Finset (Finset V)} {h₁ h₂ : ℕ} {P : Finset V}
    (hle : h₁ ≤ h₂) (hb : BalHierarchy F h₁ P) : BalHierarchy F h₂ P := by
  induction hb generalizing h₂ with
  | leaf hcard h2b => exact .leaf hcard h2b
  | @split h P Q R h2b hQ hR hdisj hunion _ _ ihQ ihR =>
    cases h₂ with
    | zero => omega
    | succ h₂' =>
      exact .split h2b hQ hR hdisj hunion (ihQ (Nat.le_of_succ_le_succ hle))
        (ihR (Nat.le_of_succ_le_succ hle))

lemma BalHierarchy.nonempty {F : Finset (Finset V)} {h : ℕ} {P : Finset V}
    (hb : BalHierarchy F h P) : P.Nonempty := by
  cases hb with
  | leaf hcard _ => exact Finset.card_pos.mp (by omega)
  | split _ hQ _ _ hunion _ _ =>
    rw [← hunion]
    exact hQ.mono Finset.subset_union_left

lemma BalHierarchy.twoBoundary {F : Finset (Finset V)} {h : ℕ} {P : Finset V}
    (hb : BalHierarchy F h P) : IsTwoBoundary F P := by
  cases hb with
  | leaf _ h2b => exact h2b
  | split h2b _ _ _ _ _ _ => exact h2b

lemma BalHierarchy.split_opt {F : Finset (Finset V)} {h : ℕ} {P Q R : Finset V}
    (hP : P.Nonempty) (h2b : IsTwoBoundary F P)
    (hdisj : Disjoint Q R) (hunion : Q ∪ R = P)
    (hQ : Q.Nonempty → BalHierarchy F h Q)
    (hR : R.Nonempty → BalHierarchy F h R) :
    BalHierarchy F (h + 1) P := by
  by_cases hQn : Q.Nonempty
  · by_cases hRn : R.Nonempty
    · exact .split h2b hQn hRn hdisj hunion (hQ hQn) (hR hRn)
    · have hRe : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRn
      have hQP : Q = P := by simpa [hRe] using hunion
      rw [← hQP]
      exact (hQ hQn).mono (Nat.le_succ h)
  · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQn
    have hRP : R = P := by simpa [hQe] using hunion
    rw [← hRP] at hP ⊢
    exact (hR hP).mono (Nat.le_succ h)

end Basic

/-- A compatible split system on a finite ground set. -/
structure SplitSystem (V : Type*) [Fintype V] [DecidableEq V] where
  sides : Finset (Finset V)
  univ_mem : Finset.univ ∈ sides
  empty_mem : ∅ ∈ sides
  singleton_mem : ∀ v : V, {v} ∈ sides
  compl_mem : ∀ s ∈ sides, sᶜ ∈ sides
  compatible : ∀ s ∈ sides, ∀ t ∈ sides,
    s ⊆ t ∨ t ⊆ s ∨ Disjoint s t ∨ s ∪ t = Finset.univ

/-- A compatible split system with centroid and median partitions. -/
structure BinarySplitSystem (V : Type*) [Fintype V] [DecidableEq V]
    extends SplitSystem V where
  centroid : ∀ P : Finset V, 3 ≤ P.card →
    ∃ U V' W, U ∈ sides ∧ V' ∈ sides ∧ W ∈ sides ∧
      IsPartition3 U V' W ∧
      2 * (U ∩ P).card ≤ P.card ∧
      2 * (V' ∩ P).card ≤ P.card ∧
      2 * (W ∩ P).card ≤ P.card
  median : ∀ A B C : Finset V,
    A ∈ sides → B ∈ sides → C ∈ sides →
    A.Nonempty → B.Nonempty → C.Nonempty →
    Disjoint A B → Disjoint A C → Disjoint B C →
    ∃ U V' W, U ∈ sides ∧ V' ∈ sides ∧ W ∈ sides ∧
      IsPartition3 U V' W ∧ A ⊆ U ∧ B ⊆ V' ∧ C ⊆ W

section Rebalance

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma SplitSystem.isTwoBoundary_of_mem (S : SplitSystem V) {P : Finset V}
    (hP : P ∈ S.sides) : IsTwoBoundary S.sides P := by
  refine ⟨Pᶜ, ∅, S.compl_mem P hP, S.empty_mem, Finset.disjoint_empty_right Pᶜ, ?_⟩
  simp

lemma SplitSystem.balHierarchy_card_two (S : SplitSystem V) {P : Finset V}
    (hcard : P.card = 2) (h2b : IsTwoBoundary S.sides P) :
    BalHierarchy S.sides 1 P := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  refine BalHierarchy.split h2b (Finset.singleton_nonempty a) (Finset.singleton_nonempty b)
    (Finset.disjoint_singleton.mpr hab) ?_ ?_ ?_
  · ext x
    simp
  · exact .leaf (Finset.card_singleton a) (S.isTwoBoundary_of_mem (S.singleton_mem a))
  · exact .leaf (Finset.card_singleton b) (S.isTwoBoundary_of_mem (S.singleton_mem b))

/-- A side disjoint from `P` is a subset of one part of a partition if no single part contains `P`. -/
lemma SplitSystem.hole_subset_part (S : SplitSystem V) {U V' W P A : Finset V}
    (hU : U ∈ S.sides) (hV : V' ∈ S.sides) (hW : W ∈ S.sides)
    (hpart : IsPartition3 U V' W)
    (hPU : ¬ P ⊆ U) (hPV : ¬ P ⊆ V') (hPW : ¬ P ⊆ W)
    (hA : A ∈ S.sides) (hAP : Disjoint A P) :
    A ⊆ U ∨ A ⊆ V' ∨ A ⊆ W := by
  have no_cover : ∀ X, ¬ P ⊆ X → A ∪ X ≠ Finset.univ := by
    intro X hPX hcov
    apply hPX
    intro p hp
    have hmem : p ∈ A ∪ X := by
      rw [hcov]
      exact Finset.mem_univ p
    rcases Finset.mem_union.mp hmem with hpA | hpX
    · exact absurd hp (Finset.disjoint_left.mp hAP hpA)
    · exact hpX
  have no_two : ∀ X Y Z : Finset V,
      X ∪ Y ∪ Z = Finset.univ → ¬ P ⊆ Z → X ⊆ A → Y ⊆ A → False := by
    intro X Y Z hcov hPZ hXA hYA
    apply hPZ
    intro p hp
    have hmem : p ∈ X ∪ Y ∪ Z := by
      rw [hcov]
      exact Finset.mem_univ p
    simp only [Finset.mem_union] at hmem
    rcases hmem with (hpX | hpY) | hpZ
    · exact absurd hp (Finset.disjoint_left.mp hAP (hXA hpX))
    · exact absurd hp (Finset.disjoint_left.mp hAP (hYA hpY))
    · exact hpZ
  have sub_of_disj : ∀ X Y Z : Finset V,
      X ∪ Y ∪ Z = Finset.univ → Disjoint A X → Disjoint A Y → A ⊆ Z := by
    intro X Y Z hcov hAX hAY a ha
    have hmem : a ∈ X ∪ Y ∪ Z := by
      rw [hcov]
      exact Finset.mem_univ a
    simp only [Finset.mem_union] at hmem
    rcases hmem with (haX | haY) | haZ
    · exact absurd haX (Finset.disjoint_left.mp hAX ha)
    · exact absurd haY (Finset.disjoint_left.mp hAY ha)
    · exact haZ
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hnAU, hnAV, hnAW⟩
  have hcompU : U ⊆ A ∨ Disjoint A U := by
    rcases S.compatible A hA U hU with h | h | h | h
    · exact absurd h hnAU
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (no_cover U hPU)
  have hcompV : V' ⊆ A ∨ Disjoint A V' := by
    rcases S.compatible A hA V' hV with h | h | h | h
    · exact absurd h hnAV
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (no_cover V' hPV)
  have hcompW : W ⊆ A ∨ Disjoint A W := by
    rcases S.compatible A hA W hW with h | h | h | h
    · exact absurd h hnAW
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (no_cover W hPW)
  rcases hcompU with hUA | hdU <;> rcases hcompV with hVA | hdV <;> rcases hcompW with hWA | hdW
  · exact no_two U V' W hpart.2.2.2 hPW hUA hVA
  · exact no_two U V' W hpart.2.2.2 hPW hUA hVA
  · exact no_two U W V' hpart.symm23.2.2.2 hPV hUA hWA
  · exact hnAU (sub_of_disj V' W U hpart.symm13.symm12.2.2.2 hdV hdW)
  · exact no_two W V' U hpart.symm13.2.2.2 hPU hWA hVA
  · exact hnAV (sub_of_disj U W V' hpart.symm23.2.2.2 hdU hdW)
  · exact hnAW (sub_of_disj U V' W hpart.2.2.2 hdU hdV)
  · exact hnAW (sub_of_disj U V' W hpart.2.2.2 hdU hdV)

omit [Fintype V] in
private lemma not_subset_of_half {P X : Finset V}
    (hP : 3 ≤ P.card) (hhalf : 2 * (X ∩ P).card ≤ P.card) : ¬ P ⊆ X := by
  intro hsub
  have heq : X ∩ P = P := Finset.inter_eq_right.mpr hsub
  rw [heq] at hhalf
  omega

private lemma inter_part_eq_compl_union {A B U V' : Finset V}
    (hdisj : Disjoint U V') (hBV : B ⊆ V') :
    (A ∪ B)ᶜ ∩ U = (A ∪ Uᶜ)ᶜ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, not_or, not_not]
  constructor
  · rintro ⟨⟨hxA, _⟩, hxU⟩
    exact ⟨hxA, hxU⟩
  · rintro ⟨hxA, hxU⟩
    exact ⟨⟨hxA, fun hxB => Finset.disjoint_left.mp hdisj hxU (hBV hxB)⟩, hxU⟩

private lemma inter_two_parts_eq_compl_union {A B U V' W : Finset V}
    (hpart : IsPartition3 U V' W) (hAU : A ⊆ U) :
    (A ∪ B)ᶜ ∩ (V' ∪ W) = (B ∪ U)ᶜ := by
  rw [hpart.union_right_eq_compl]
  ext x
  simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨_, hxB⟩, hxU⟩
    exact ⟨hxB, hxU⟩
  · rintro ⟨hxB, hxU⟩
    exact ⟨⟨fun hxA => hxU (hAU hxA), hxB⟩, hxU⟩

private lemma inter_third_part_eq {A B U V' W : Finset V}
    (hpart : IsPartition3 U V' W) (hAU : A ⊆ U) (hBV : B ⊆ V') :
    (A ∪ B)ᶜ ∩ W = W := by
  refine Finset.inter_eq_right.mpr fun x hxW => ?_
  simp only [Finset.mem_compl, Finset.mem_union, not_or]
  exact ⟨fun hxA => Finset.disjoint_left.mp hpart.2.1 (hAU hxA) hxW,
    fun hxB => Finset.disjoint_left.mp hpart.2.2.1 (hBV hxB) hxW⟩

private lemma one_boundary_step_part (S : BinarySplitSystem V) {L : ℕ}
    {P U V' W : Finset V}
    (hPne : P.Nonempty) (hPmem : P ∈ S.sides)
    (hU : U ∈ S.sides) (hV : V' ∈ S.sides) (hW : W ∈ S.sides)
    (hpart : IsPartition3 U V' W)
    (hUc : (U ∩ P).card ≤ 2 ^ L)
    (hVc : (V' ∩ P).card ≤ 2 ^ L)
    (hWc : (W ∩ P).card ≤ 2 ^ L)
    (hsub : Pᶜ ⊆ W)
    (ih1 : ∀ Q, Q.Nonempty → Q.card ≤ 2 ^ L → Q ∈ S.sides → BalHierarchy S.sides (3 * L) Q)
    (ih2 : ∀ Q, Q.Nonempty → Q.card ≤ 2 ^ L → IsTwoBoundary S.sides Q →
      BalHierarchy S.sides (3 * L + 2) Q) :
    BalHierarchy S.sides (3 * (L + 1)) P := by
  have hUsubP : U ⊆ P := fun x hx => by
    by_contra hxP
    exact Finset.disjoint_left.mp hpart.2.1 hx (hsub (Finset.mem_compl.mpr hxP))
  have hVsubP : V' ⊆ P := fun x hx => by
    by_contra hxP
    exact Finset.disjoint_left.mp hpart.2.2.1 hx (hsub (Finset.mem_compl.mpr hxP))
  have hUeq : P ∩ U = U := Finset.inter_eq_right.mpr hUsubP
  have hVeq : P ∩ V' = V' := Finset.inter_eq_right.mpr hVsubP
  have hUVeq : P ∩ (U ∪ V') = Wᶜ := by
    rw [Finset.inter_union_distrib_left, hUeq, hVeq, hpart.union_left_eq_compl]
  have hPW2b : IsTwoBoundary S.sides (P ∩ W) := by
    refine ⟨Pᶜ, Wᶜ, S.compl_mem P hPmem, S.compl_mem W hW, disjoint_compl_right_of_subset hsub, ?_⟩
    ext x
    simp
  have hUV2b : IsTwoBoundary S.sides (P ∩ (U ∪ V')) := by
    rw [hUVeq]
    exact S.toSplitSystem.isTwoBoundary_of_mem (S.compl_mem W hW)
  have hUbal : (P ∩ U).Nonempty → BalHierarchy S.sides (3 * L) (P ∩ U) := by
    intro hne
    rw [hUeq] at hne ⊢
    exact ih1 U hne (by simpa [Finset.inter_comm, hUeq] using hUc) hU
  have hVbal : (P ∩ V').Nonempty → BalHierarchy S.sides (3 * L) (P ∩ V') := by
    intro hne
    rw [hVeq] at hne ⊢
    exact ih1 V' hne (by simpa [Finset.inter_comm, hVeq] using hVc) hV
  have hUVbal : (P ∩ (U ∪ V')).Nonempty → BalHierarchy S.sides (3 * L + 2) (P ∩ (U ∪ V')) := by
    intro hne
    have h1 : BalHierarchy S.sides (3 * L + 1) (P ∩ (U ∪ V')) :=
      BalHierarchy.split_opt hne hUV2b (by rw [hUeq, hVeq]; exact hpart.1)
        (by rw [Finset.inter_union_distrib_left]) hUbal hVbal
    exact h1.mono (by omega)
  have hWbal : (P ∩ W).Nonempty → BalHierarchy S.sides (3 * L + 2) (P ∩ W) := fun hne =>
    ih2 (P ∩ W) hne (by simpa [Finset.inter_comm] using hWc) hPW2b
  have hpart' := hpart.symm13.symm23
  have hsplit : P ∩ W ∪ P ∩ (U ∪ V') = P := by
    simpa [Finset.union_comm] using hpart'.inter_split_first (P := P)
  have hdisj : Disjoint (P ∩ W) (P ∩ (U ∪ V')) := by
    simpa [Finset.union_comm] using hpart'.inter_disjoint_first (P := P)
  have hres := BalHierarchy.split_opt hPne (S.toSplitSystem.isTwoBoundary_of_mem hPmem)
    hdisj hsplit hWbal hUVbal
  exact hres.mono (by omega)

private lemma two_boundary_distinct_step (S : BinarySplitSystem V) {L : ℕ}
    {P A B U V' W : Finset V}
    (hPne : P.Nonempty) (hA : A ∈ S.sides) (hB : B ∈ S.sides)
    (hAB : Disjoint A B) (hPeq : P = (A ∪ B)ᶜ)
    (hU : U ∈ S.sides) (hV : V' ∈ S.sides) (hW : W ∈ S.sides)
    (hpart : IsPartition3 U V' W)
    (hUc : (U ∩ P).card ≤ 2 ^ L)
    (hVc : (V' ∩ P).card ≤ 2 ^ L)
    (hWc : (W ∩ P).card ≤ 2 ^ L)
    (hAU : A ⊆ U) (hBV : B ⊆ V')
    (ih1 : ∀ Q, Q.Nonempty → Q.card ≤ 2 ^ L → Q ∈ S.sides → BalHierarchy S.sides (3 * L) Q)
    (ih2 : ∀ Q, Q.Nonempty → Q.card ≤ 2 ^ L → IsTwoBoundary S.sides Q →
      BalHierarchy S.sides (3 * L + 2) Q) :
    BalHierarchy S.sides (3 * (L + 1) + 2) P := by
  have hP2b : IsTwoBoundary S.sides P := ⟨A, B, hA, hB, hAB, hPeq⟩
  have hPU2b : IsTwoBoundary S.sides (P ∩ U) :=
    ⟨A, Uᶜ, hA, S.compl_mem U hU, disjoint_compl_right_of_subset hAU,
      by rw [hPeq]; exact inter_part_eq_compl_union hpart.1 hBV⟩
  have hPV2b : IsTwoBoundary S.sides (P ∩ V') :=
    ⟨B, V'ᶜ, hB, S.compl_mem V' hV, disjoint_compl_right_of_subset hBV,
      by rw [hPeq, Finset.union_comm A B]; exact inter_part_eq_compl_union hpart.1.symm hAU⟩
  have hPWeq : P ∩ W = W := by
    rw [hPeq]
    exact inter_third_part_eq hpart hAU hBV
  have hPVW2b : IsTwoBoundary S.sides (P ∩ (V' ∪ W)) :=
    ⟨B, U, hB, hU, (hpart.1.mono_right hBV).symm,
      by rw [hPeq]; exact inter_two_parts_eq_compl_union hpart hAU⟩
  have hUbal : (P ∩ U).Nonempty → BalHierarchy S.sides (3 * L + 3) (P ∩ U) := fun hne =>
    (ih2 (P ∩ U) hne (by simpa [Finset.inter_comm] using hUc) hPU2b).mono (by omega)
  have hVbal : (P ∩ V').Nonempty → BalHierarchy S.sides (3 * L + 2) (P ∩ V') := fun hne =>
    ih2 (P ∩ V') hne (by simpa [Finset.inter_comm] using hVc) hPV2b
  have hWbal : (P ∩ W).Nonempty → BalHierarchy S.sides (3 * L + 2) (P ∩ W) := by
    intro hne
    rw [hPWeq] at hne ⊢
    exact (ih1 W hne (by simpa [Finset.inter_comm, hPWeq] using hWc) hW).mono (by omega)
  have hVWbal : (P ∩ (V' ∪ W)).Nonempty → BalHierarchy S.sides (3 * L + 3) (P ∩ (V' ∪ W)) := by
    intro hne
    refine BalHierarchy.split_opt hne hPVW2b ?_ (by rw [Finset.inter_union_distrib_left]) hVbal hWbal
    exact hpart.2.2.1.mono Finset.inter_subset_right Finset.inter_subset_right
  have hres := BalHierarchy.split_opt hPne hP2b (hpart.inter_disjoint_first (P := P))
    (hpart.inter_split_first (P := P)) hUbal hVWbal
  exact hres.mono (by omega)

private lemma two_boundary_same_step (S : BinarySplitSystem V) {L : ℕ}
    {P A B W : Finset V}
    (hPne : P.Nonempty) (hPcard : P.card ≤ 2 ^ (L + 1))
    (hA : A ∈ S.sides) (hB : B ∈ S.sides)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : Disjoint A B) (hPeq : P = (A ∪ B)ᶜ)
    (hW : W ∈ S.sides) (hWc : (W ∩ P).card ≤ 2 ^ L) (hPW : ¬ P ⊆ W)
    (hAW : A ⊆ W) (hBW : B ⊆ W)
    (ih2 : ∀ Q, Q.Nonempty → Q.card ≤ 2 ^ L → IsTwoBoundary S.sides Q →
      BalHierarchy S.sides (3 * L + 2) Q)
    (h1_next : ∀ Q, Q.Nonempty → Q.card ≤ 2 ^ (L + 1) → Q ∈ S.sides →
      BalHierarchy S.sides (3 * (L + 1)) Q) :
    BalHierarchy S.sides (3 * (L + 1) + 2) P := by
  have hP2b : IsTwoBoundary S.sides P := ⟨A, B, hA, hB, hAB, hPeq⟩
  have hWcne : (Wᶜ).Nonempty := by
    obtain ⟨p, _, hpW⟩ := Finset.not_subset.mp hPW
    exact ⟨p, Finset.mem_compl.mpr hpW⟩
  obtain ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, hmpart, hAM₁, hBM₂, hWcM₃⟩ :=
    S.median A B Wᶜ hA hB (S.compl_mem W hW) hAne hBne hWcne hAB
      (disjoint_compl_right_of_subset hAW)
      (disjoint_compl_right_of_subset hBW)
  have hM₁W : M₁ ⊆ W := fun x hx => by
    by_contra hxW
    exact Finset.disjoint_left.mp hmpart.2.1 hx (hWcM₃ (Finset.mem_compl.mpr hxW))
  have hM₂W : M₂ ⊆ W := fun x hx => by
    by_contra hxW
    exact Finset.disjoint_left.mp hmpart.2.2.1 hx (hWcM₃ (Finset.mem_compl.mpr hxW))
  have hM₁c : (P ∩ M₁).card ≤ 2 ^ L :=
    (Finset.card_le_card fun x hx => by
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hM₁W hx.2, hx.1⟩).trans hWc
  have hM₂c : (P ∩ M₂).card ≤ 2 ^ L :=
    (Finset.card_le_card fun x hx => by
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hM₂W hx.2, hx.1⟩).trans hWc
  have hPM₁2b : IsTwoBoundary S.sides (P ∩ M₁) :=
    ⟨A, M₁ᶜ, hA, S.compl_mem M₁ hM₁, disjoint_compl_right_of_subset hAM₁,
      by rw [hPeq]; exact inter_part_eq_compl_union hmpart.1 hBM₂⟩
  have hPM₂2b : IsTwoBoundary S.sides (P ∩ M₂) :=
    ⟨B, M₂ᶜ, hB, S.compl_mem M₂ hM₂, disjoint_compl_right_of_subset hBM₂,
      by rw [hPeq, Finset.union_comm A B]; exact inter_part_eq_compl_union hmpart.1.symm hAM₁⟩
  have hPM₃eq : P ∩ M₃ = M₃ := by
    rw [hPeq]
    exact inter_third_part_eq hmpart hAM₁ hBM₂
  have hPM₂₃2b : IsTwoBoundary S.sides (P ∩ (M₂ ∪ M₃)) :=
    ⟨B, M₁, hB, hM₁, (hmpart.1.mono_right hBM₂).symm,
      by rw [hPeq]; exact inter_two_parts_eq_compl_union hmpart hAM₁⟩
  have hM₁bal : (P ∩ M₁).Nonempty → BalHierarchy S.sides (3 * L + 4) (P ∩ M₁) := fun hne =>
    (ih2 (P ∩ M₁) hne hM₁c hPM₁2b).mono (by omega)
  have hM₂bal : (P ∩ M₂).Nonempty → BalHierarchy S.sides (3 * L + 3) (P ∩ M₂) := fun hne =>
    (ih2 (P ∩ M₂) hne hM₂c hPM₂2b).mono (by omega)
  have hM₃bal : (P ∩ M₃).Nonempty → BalHierarchy S.sides (3 * L + 3) (P ∩ M₃) := by
    intro hne
    have hM₃c : M₃.card ≤ 2 ^ (L + 1) := by
      rw [← hPM₃eq]
      exact (Finset.card_le_card Finset.inter_subset_left).trans hPcard
    rw [hPM₃eq] at hne ⊢
    exact (h1_next M₃ hne hM₃c hM₃).mono (by omega)
  have hM₂₃bal : (P ∩ (M₂ ∪ M₃)).Nonempty →
      BalHierarchy S.sides (3 * L + 4) (P ∩ (M₂ ∪ M₃)) := by
    intro hne
    refine BalHierarchy.split_opt hne hPM₂₃2b ?_ (by rw [Finset.inter_union_distrib_left])
      hM₂bal hM₃bal
    exact hmpart.2.2.1.mono Finset.inter_subset_right Finset.inter_subset_right
  have hres := BalHierarchy.split_opt hPne hP2b (hmpart.inter_disjoint_first (P := P))
    (hmpart.inter_split_first (P := P)) hM₁bal hM₂₃bal
  exact hres.mono (by omega)

/-- Combined induction for one-boundary and two-boundary rebalance bounds. -/
theorem rebalance_ind (S : BinarySplitSystem V) (L : ℕ) :
    (∀ P : Finset V, P.Nonempty → P.card ≤ 2 ^ L → P ∈ S.sides →
      BalHierarchy S.sides (3 * L) P) ∧
    (∀ P : Finset V, P.Nonempty → P.card ≤ 2 ^ L → IsTwoBoundary S.sides P →
      BalHierarchy S.sides (3 * L + 2) P) := by
  induction L with
  | zero =>
    constructor
    · intro P hne hcard hmem
      have hc1 : P.card = 1 := by
        have hpos : 0 < P.card := Finset.card_pos.mpr hne
        omega
      exact .leaf hc1 (S.toSplitSystem.isTwoBoundary_of_mem hmem)
    · intro P hne hcard h2b
      have hc1 : P.card = 1 := by
        have hpos : 0 < P.card := Finset.card_pos.mpr hne
        omega
      exact .leaf hc1 h2b
  | succ L ih =>
    rcases ih with ⟨ih1, ih2⟩
    have h1_next : ∀ P : Finset V, P.Nonempty → P.card ≤ 2 ^ (L + 1) → P ∈ S.sides →
        BalHierarchy S.sides (3 * (L + 1)) P := by
      intro P hne hcard hmem
      by_cases hc1 : P.card = 1
      · exact .leaf hc1 (S.toSplitSystem.isTwoBoundary_of_mem hmem)
      · by_cases hc2 : P.card = 2
        · exact (S.toSplitSystem.balHierarchy_card_two hc2
            (S.toSplitSystem.isTwoBoundary_of_mem hmem)).mono (by omega)
        · have hge3 : 3 ≤ P.card := by
            have hpos : 0 < P.card := Finset.card_pos.mpr hne
            omega
          obtain ⟨U, V', W, hU, hV, hW, hpart, hUh, hVh, hWh⟩ := S.centroid P hge3
          have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by
            rw [pow_succ, mul_comm]
          have hUc : (U ∩ P).card ≤ 2 ^ L := by omega
          have hVc : (V' ∩ P).card ≤ 2 ^ L := by omega
          have hWc : (W ∩ P).card ≤ 2 ^ L := by omega
          have hloc := S.toSplitSystem.hole_subset_part hU hV hW hpart
            (not_subset_of_half hge3 hUh) (not_subset_of_half hge3 hVh)
            (not_subset_of_half hge3 hWh) (S.compl_mem P hmem) disjoint_compl_left
          rcases hloc with hsub | hsub | hsub
          · exact one_boundary_step_part S hne hmem hW hV hU hpart.symm13
              hWc hVc hUc hsub ih1 ih2
          · exact one_boundary_step_part S hne hmem hU hW hV hpart.symm23
              hUc hWc hVc hsub ih1 ih2
          · exact one_boundary_step_part S hne hmem hU hV hW hpart
              hUc hVc hWc hsub ih1 ih2
    refine ⟨h1_next, ?_⟩
    intro P hne hcard h2b
    by_cases hc1 : P.card = 1
    · exact .leaf hc1 h2b
    · by_cases hc2 : P.card = 2
      · exact (S.toSplitSystem.balHierarchy_card_two hc2 h2b).mono (by omega)
      · have hge3 : 3 ≤ P.card := by
          have hpos : 0 < P.card := Finset.card_pos.mpr hne
          omega
        rcases h2b with ⟨A, B, hA, hB, hAB, hPeq⟩
        by_cases hAne : A.Nonempty
        · by_cases hBne : B.Nonempty
          · obtain ⟨U, V', W, hU, hV, hW, hpart, hUh, hVh, hWh⟩ := S.centroid P hge3
            have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by
              rw [pow_succ, mul_comm]
            have hUc : (U ∩ P).card ≤ 2 ^ L := by omega
            have hVc : (V' ∩ P).card ≤ 2 ^ L := by omega
            have hWc : (W ∩ P).card ≤ 2 ^ L := by omega
            have hPU : ¬ P ⊆ U := not_subset_of_half hge3 hUh
            have hPV : ¬ P ⊆ V' := not_subset_of_half hge3 hVh
            have hPW : ¬ P ⊆ W := not_subset_of_half hge3 hWh
            have hAP : Disjoint A P := by
              rw [hPeq]
              exact disjoint_compl_right_of_subset Finset.subset_union_left
            have hBP : Disjoint B P := by
              rw [hPeq]
              exact disjoint_compl_right_of_subset Finset.subset_union_right
            have hlocA := S.toSplitSystem.hole_subset_part hU hV hW hpart hPU hPV hPW hA hAP
            have hlocB := S.toSplitSystem.hole_subset_part hU hV hW hpart hPU hPV hPW hB hBP
            rcases hlocA with hAU | hAV | hAW <;> rcases hlocB with hBU | hBV | hBW
            · exact two_boundary_same_step S hne hcard hA hB hAne hBne hAB hPeq
                hU hUc hPU hAU hBU ih2 h1_next
            · exact two_boundary_distinct_step S hne hA hB hAB hPeq hU hV hW hpart
                hUc hVc hWc hAU hBV ih1 ih2
            · exact two_boundary_distinct_step S hne hA hB hAB hPeq hU hW hV hpart.symm23
                hUc hWc hVc hAU hBW ih1 ih2
            · exact two_boundary_distinct_step S hne hA hB hAB hPeq hV hU hW hpart.symm12
                hVc hUc hWc hAV hBU ih1 ih2
            · exact two_boundary_same_step S hne hcard hA hB hAne hBne hAB hPeq
                hV hVc hPV hAV hBV ih2 h1_next
            · exact two_boundary_distinct_step S hne hA hB hAB hPeq hV hW hU
                hpart.symm12.symm23 hVc hWc hUc hAV hBW ih1 ih2
            · exact two_boundary_distinct_step S hne hA hB hAB hPeq hW hU hV
                hpart.symm13.symm23 hWc hUc hVc hAW hBU ih1 ih2
            · exact two_boundary_distinct_step S hne hA hB hAB hPeq hW hV hU hpart.symm13
                hWc hVc hUc hAW hBV ih1 ih2
            · exact two_boundary_same_step S hne hcard hA hB hAne hBne hAB hPeq
                hW hWc hPW hAW hBW ih2 h1_next
          · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
            have hPmem : P ∈ S.sides := by
              rw [hPeq, hBe, Finset.union_empty]
              exact S.compl_mem A hA
            exact (h1_next P hne hcard hPmem).mono (by omega)
        · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          have hPmem : P ∈ S.sides := by
            rw [hPeq, hAe, Finset.empty_union]
            exact S.compl_mem B hB
          exact (h1_next P hne hcard hPmem).mono (by omega)

/-- A nonempty side with a maximum of `2 ^ L` elements has a binary hierarchy of maximum depth `3 * L`. -/
theorem rebalance_one_boundary (S : BinarySplitSystem V) (L : ℕ) (P : Finset V)
    (hne : P.Nonempty) (hcard : P.card ≤ 2 ^ L) (hmem : P ∈ S.sides) :
    BalHierarchy S.sides (3 * L) P :=
  (rebalance_ind S L).1 P hne hcard hmem

/-- A nonempty two-boundary cluster with a maximum of `2 ^ L` elements has maximum depth `3 * L + 2`. -/
theorem rebalance_two_boundary (S : BinarySplitSystem V) (L : ℕ) (P A B : Finset V)
    (hne : P.Nonempty) (hcard : P.card ≤ 2 ^ L)
    (hA : A ∈ S.sides) (hB : B ∈ S.sides) (hAB : Disjoint A B) (hPeq : P = (A ∪ B)ᶜ) :
    BalHierarchy S.sides (3 * L + 2) P :=
  (rebalance_ind S L).2 P hne hcard ⟨A, B, hA, hB, hAB, hPeq⟩

/-- The full ground set with a maximum of `2 ^ L` elements has a binary hierarchy of maximum depth `3 * L`. -/
theorem rebalance_root (S : BinarySplitSystem V) (L : ℕ)
    (hne : Nonempty V) (hcard : Fintype.card V ≤ 2 ^ L) :
    BalHierarchy S.sides (3 * L) Finset.univ :=
  rebalance_one_boundary S L Finset.univ Finset.univ_nonempty
    (by simpa [Finset.card_univ] using hcard) S.univ_mem

end Rebalance

section SplitAxiom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each side with a minimum of two elements splits into two nonempty disjoint sides. -/
def HasBinarySplit (S : SplitSystem V) : Prop :=
  ∀ s ∈ S.sides, 2 ≤ s.card →
    ∃ u v, u ∈ S.sides ∧ v ∈ S.sides ∧ u.Nonempty ∧ v.Nonempty ∧ Disjoint u v ∧ u ∪ v = s

/-- The binary split axiom gives the centroid property. -/
theorem SplitSystem.centroid_of_splitTwo (S : SplitSystem V) (hsplit : HasBinarySplit S)
    (P : Finset V) (hP : 3 ≤ P.card) :
    ∃ U V' W, U ∈ S.sides ∧ V' ∈ S.sides ∧ W ∈ S.sides ∧
      IsPartition3 U V' W ∧
      2 * (U ∩ P).card ≤ P.card ∧
      2 * (V' ∩ P).card ≤ P.card ∧
      2 * (W ∩ P).card ≤ P.card := by
  let cand := S.sides.filter (fun s => P.card < 2 * (s ∩ P).card)
  have hcand : cand.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨S.univ_mem, ?_⟩⟩
    simp only [Finset.univ_inter]
    omega
  obtain ⟨s, hs_cand, hs_min⟩ := Finset.exists_min_image cand Finset.card hcand
  obtain ⟨hs_mem, hs_gt⟩ := Finset.mem_filter.mp hs_cand
  have hs2 : 2 ≤ s.card := by
    have hle : (s ∩ P).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨U, V', hU, hV, hUne, hVne, hUV, hUVeq⟩ := hsplit s hs_mem hs2
  have hcard_sum : U.card + V'.card = s.card := by
    rw [← Finset.card_union_of_disjoint hUV, hUVeq]
  have hUlt : U.card < s.card := by
    have hVpos : 0 < V'.card := Finset.card_pos.mpr hVne
    omega
  have hVlt : V'.card < s.card := by
    have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
    omega
  have hUle : 2 * (U ∩ P).card ≤ P.card := by
    by_contra hgt
    push_neg at hgt
    have hle := hs_min U (Finset.mem_filter.mpr ⟨hU, hgt⟩)
    omega
  have hVle : 2 * (V' ∩ P).card ≤ P.card := by
    by_contra hgt
    push_neg at hgt
    have hle := hs_min V' (Finset.mem_filter.mpr ⟨hV, hgt⟩)
    omega
  have hWle : 2 * (sᶜ ∩ P).card ≤ P.card := by
    have hdisj : Disjoint (s ∩ P) (sᶜ ∩ P) :=
      disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion : s ∩ P ∪ sᶜ ∩ P = P := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      constructor
      · rintro (⟨_, hxP⟩ | ⟨_, hxP⟩)
        · exact hxP
        · exact hxP
      · intro hxP
        by_cases hxs : x ∈ s
        · exact Or.inl ⟨hxs, hxP⟩
        · exact Or.inr ⟨hxs, hxP⟩
    have hsum : (s ∩ P).card + (sᶜ ∩ P).card = P.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  refine ⟨U, V', sᶜ, hU, hV, S.compl_mem s hs_mem, ?_, hUle, hVle, hWle⟩
  refine ⟨hUV, disjoint_compl_right_of_subset (by rw [← hUVeq]; exact Finset.subset_union_left),
    disjoint_compl_right_of_subset (by rw [← hUVeq]; exact Finset.subset_union_right), ?_⟩
  rw [hUVeq, Finset.union_compl]

/-- The binary split axiom gives the median property. -/
theorem SplitSystem.median_of_splitTwo (S : SplitSystem V) (hsplit : HasBinarySplit S)
    (A B C : Finset V)
    (hA : A ∈ S.sides) (hB : B ∈ S.sides) (hC : C ∈ S.sides)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ U V' W, U ∈ S.sides ∧ V' ∈ S.sides ∧ W ∈ S.sides ∧
      IsPartition3 U V' W ∧ A ⊆ U ∧ B ⊆ V' ∧ C ⊆ W := by
  let cand := S.sides.filter (fun s => A ⊆ s ∧ B ⊆ s ∧ Disjoint s C)
  have hcand : cand.Nonempty :=
    ⟨Cᶜ, Finset.mem_filter.mpr ⟨S.compl_mem C hC, subset_compl_of_disjoint hAC,
      subset_compl_of_disjoint hBC, disjoint_compl_left⟩⟩
  obtain ⟨s, hs_cand, hs_min⟩ := Finset.exists_min_image cand Finset.card hcand
  obtain ⟨hs_mem, hAs, hBs, hsC⟩ := Finset.mem_filter.mp hs_cand
  have hs2 : 2 ≤ s.card := by
    have hcard := Finset.card_le_card (Finset.union_subset hAs hBs)
    rw [Finset.card_union_of_disjoint hAB] at hcard
    have hApos : 0 < A.card := Finset.card_pos.mpr hAne
    have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
    omega
  obtain ⟨U, V', hU, hV, hUne, hVne, hUV, hUVeq⟩ := hsplit s hs_mem hs2
  have hcard_sum : U.card + V'.card = s.card := by
    rw [← Finset.card_union_of_disjoint hUV, hUVeq]
  have hUlt : U.card < s.card := by
    have hVpos : 0 < V'.card := Finset.card_pos.mpr hVne
    omega
  have hVlt : V'.card < s.card := by
    have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
    omega
  have hpart : IsPartition3 U V' sᶜ :=
    ⟨hUV, disjoint_compl_right_of_subset (by rw [← hUVeq]; exact Finset.subset_union_left),
      disjoint_compl_right_of_subset (by rw [← hUVeq]; exact Finset.subset_union_right),
      by rw [hUVeq, Finset.union_compl]⟩
  have hCs : C ⊆ sᶜ := subset_compl_of_disjoint hsC.symm
  have side_in_half : ∀ X ∈ S.sides, X ⊆ s → ¬ s ⊆ X → X ⊆ U ∨ X ⊆ V' := by
    intro X hX hXs hnsX
    have hnoU : X ∪ U ≠ Finset.univ := by
      intro hcov
      obtain ⟨c, hcC⟩ := hCne
      have hc : c ∈ X ∪ U := by
        rw [hcov]
        exact Finset.mem_univ c
      have hcs : c ∈ s := by
        rcases Finset.mem_union.mp hc with hcX | hcU
        · exact hXs hcX
        · rw [← hUVeq]
          exact Finset.mem_union_left V' hcU
      exact Finset.disjoint_left.mp hsC hcs hcC
    have hnoV : X ∪ V' ≠ Finset.univ := by
      intro hcov
      obtain ⟨c, hcC⟩ := hCne
      have hc : c ∈ X ∪ V' := by
        rw [hcov]
        exact Finset.mem_univ c
      have hcs : c ∈ s := by
        rcases Finset.mem_union.mp hc with hcX | hcV
        · exact hXs hcX
        · rw [← hUVeq]
          exact Finset.mem_union_right U hcV
      exact Finset.disjoint_left.mp hsC hcs hcC
    rcases S.compatible X hX U hU with hXU | hUX | hdXU | hcovU
    · exact Or.inl hXU
    · rcases S.compatible X hX V' hV with hXV | hVX | hdXV | hcovV
      · exact Or.inr hXV
      · exfalso
        apply hnsX
        rw [← hUVeq]
        exact Finset.union_subset hUX hVX
      · refine Or.inl fun x hx => ?_
        have hxs : x ∈ U ∪ V' := by
          rw [hUVeq]
          exact hXs hx
        rcases Finset.mem_union.mp hxs with hxU | hxV
        · exact hxU
        · exact absurd hxV (Finset.disjoint_left.mp hdXV hx)
      · exact absurd hcovV hnoV
    · refine Or.inr fun x hx => ?_
      have hxs : x ∈ U ∪ V' := by
        rw [hUVeq]
        exact hXs hx
      rcases Finset.mem_union.mp hxs with hxU | hxV
      · exact absurd hxU (Finset.disjoint_left.mp hdXU hx)
      · exact hxV
    · exact absurd hcovU hnoU
  have hnsA : ¬ s ⊆ A := by
    intro hsA
    obtain ⟨b, hbB⟩ := hBne
    exact Finset.disjoint_left.mp hAB (hsA (hBs hbB)) hbB
  have hnsB : ¬ s ⊆ B := by
    intro hsB
    obtain ⟨a, haA⟩ := hAne
    exact Finset.disjoint_left.mp hAB haA (hsB (hAs haA))
  rcases side_in_half A hA hAs hnsA with hAU | hAV <;>
    rcases side_in_half B hB hBs hnsB with hBU | hBV
  · exfalso
    have hUC : Disjoint U C := hsC.mono_left (by rw [← hUVeq]; exact Finset.subset_union_left)
    have hle := hs_min U (Finset.mem_filter.mpr ⟨hU, hAU, hBU, hUC⟩)
    omega
  · exact ⟨U, V', sᶜ, hU, hV, S.compl_mem s hs_mem, hpart, hAU, hBV, hCs⟩
  · exact ⟨V', U, sᶜ, hV, hU, S.compl_mem s hs_mem, hpart.symm12, hAV, hBU, hCs⟩
  · exfalso
    have hVC : Disjoint V' C := hsC.mono_left (by rw [← hUVeq]; exact Finset.subset_union_right)
    have hle := hs_min V' (Finset.mem_filter.mpr ⟨hV, hAV, hBV, hVC⟩)
    omega

/-- The binary split axiom gives the two partition properties. -/
def BinarySplitSystem.ofSplitTwo (S : SplitSystem V) (hsplit : HasBinarySplit S) :
    BinarySplitSystem V where
  toSplitSystem := S
  centroid := S.centroid_of_splitTwo hsplit
  median := S.median_of_splitTwo hsplit

end SplitAxiom

section BinTreeModel

/-- A rooted binary leaf tree with labels in `V`. -/
inductive BinTree (V : Type*) where
  | leaf (v : V)
  | node (left right : BinTree V)

namespace BinTree

variable {V : Type*} [DecidableEq V]

/-- The set of leaf labels in a binary tree. -/
def leaves : BinTree V → Finset V
  | .leaf v => {v}
  | .node l r => l.leaves ∪ r.leaves

/-- Each internal node has disjoint left and right leaf sets. -/
def DisjointSubtrees : BinTree V → Prop
  | .leaf _ => True
  | .node l r => Disjoint l.leaves r.leaves ∧ l.DisjointSubtrees ∧ r.DisjointSubtrees

/-- All leaf sets of subtrees of a binary tree. -/
def subtrees : BinTree V → Finset (Finset V)
  | .leaf v => {{v}}
  | .node l r => insert (l.leaves ∪ r.leaves) (l.subtrees ∪ r.subtrees)

lemma leaves_nonempty (t : BinTree V) : t.leaves.Nonempty := by
  induction t with
  | leaf v => exact Finset.singleton_nonempty v
  | node l r ihl _ => exact ihl.mono Finset.subset_union_left

lemma leaves_mem_subtrees (t : BinTree V) : t.leaves ∈ t.subtrees := by
  cases t with
  | leaf v => simp [leaves, subtrees]
  | node l r => simp [leaves, subtrees]

lemma subset_leaves_of_mem_subtrees {t : BinTree V} {s : Finset V}
    (hs : s ∈ t.subtrees) : s ⊆ t.leaves := by
  induction t with
  | leaf v =>
    simp only [subtrees, Finset.mem_singleton] at hs
    rw [hs, leaves]
  | node l r ihl ihr =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hsl | hsr
    · exact Finset.Subset.refl _
    · exact (ihl hsl).trans Finset.subset_union_left
    · exact (ihr hsr).trans Finset.subset_union_right

lemma singleton_mem_subtrees {t : BinTree V} {v : V} (hv : v ∈ t.leaves) :
    {v} ∈ t.subtrees := by
  induction t with
  | leaf w =>
    simp only [leaves, Finset.mem_singleton] at hv
    simp [subtrees, hv]
  | node l r ihl ihr =>
    simp only [leaves, Finset.mem_union] at hv
    simp only [subtrees, Finset.mem_insert, Finset.mem_union]
    rcases hv with hvl | hvr
    · exact Or.inr (Or.inl (ihl hvl))
    · exact Or.inr (Or.inr (ihr hvr))

lemma subtrees_laminar {t : BinTree V} (ht : t.DisjointSubtrees) :
    ∀ s₁ ∈ t.subtrees, ∀ s₂ ∈ t.subtrees, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ ∨ Disjoint s₁ s₂ := by
  induction t with
  | leaf v =>
    intro s₁ h₁ s₂ h₂
    simp only [subtrees, Finset.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
    exact Or.inl (Finset.Subset.refl _)
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    intro s₁ h₁ s₂ h₂
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at h₁ h₂
    rcases h₁ with rfl | h₁l | h₁r
    · rcases h₂ with rfl | h₂l | h₂r
      · exact Or.inl (Finset.Subset.refl _)
      · exact Or.inr (Or.inl ((subset_leaves_of_mem_subtrees h₂l).trans Finset.subset_union_left))
      · exact Or.inr (Or.inl ((subset_leaves_of_mem_subtrees h₂r).trans Finset.subset_union_right))
    · rcases h₂ with rfl | h₂l | h₂r
      · exact Or.inl ((subset_leaves_of_mem_subtrees h₁l).trans Finset.subset_union_left)
      · exact ihl hl s₁ h₁l s₂ h₂l
      · exact Or.inr (Or.inr (hdisj.mono (subset_leaves_of_mem_subtrees h₁l)
          (subset_leaves_of_mem_subtrees h₂r)))
    · rcases h₂ with rfl | h₂l | h₂r
      · exact Or.inl ((subset_leaves_of_mem_subtrees h₁r).trans Finset.subset_union_right)
      · exact Or.inr (Or.inr (hdisj.symm.mono (subset_leaves_of_mem_subtrees h₁r)
          (subset_leaves_of_mem_subtrees h₂l)))
      · exact ihr hr s₁ h₁r s₂ h₂r

lemma subtrees_splitTwo {t : BinTree V} (ht : t.DisjointSubtrees) {s : Finset V}
    (hs : s ∈ t.subtrees) (hcard : 2 ≤ s.card) :
    ∃ u v, u ∈ t.subtrees ∧ v ∈ t.subtrees ∧ u.Nonempty ∧ v.Nonempty ∧
      Disjoint u v ∧ u ∪ v = s := by
  induction t with
  | leaf w =>
    simp only [subtrees, Finset.mem_singleton] at hs
    rw [hs, Finset.card_singleton] at hcard
    omega
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hsl | hsr
    · refine ⟨l.leaves, r.leaves, ?_, ?_, l.leaves_nonempty, r.leaves_nonempty, hdisj, rfl⟩
      · simp [subtrees, leaves_mem_subtrees]
      · simp [subtrees, leaves_mem_subtrees]
    · obtain ⟨u, v, hu, hv, hune, hvne, huv, heq⟩ := ihl hl hsl
      exact ⟨u, v, by simp [subtrees, hu], by simp [subtrees, hv], hune, hvne, huv, heq⟩
    · obtain ⟨u, v, hu, hv, hune, hvne, huv, heq⟩ := ihr hr hsr
      exact ⟨u, v, by simp [subtrees, hu], by simp [subtrees, hv], hune, hvne, huv, heq⟩

lemma exists_sibling_parent {t : BinTree V} (ht : t.DisjointSubtrees) {w : Finset V}
    (hw : w ∈ t.subtrees) (hne : w ≠ t.leaves) :
    ∃ u p, u ∈ t.subtrees ∧ p ∈ t.subtrees ∧ u.Nonempty ∧ Disjoint w u ∧ w ∪ u = p := by
  induction t with
  | leaf v =>
    simp only [subtrees, Finset.mem_singleton] at hw
    exact absurd hw hne
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    simp only [leaves] at hne
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hwl | hwr
    · exact absurd rfl hne
    · by_cases heq : w = l.leaves
      · subst heq
        refine ⟨r.leaves, l.leaves ∪ r.leaves, ?_, ?_, r.leaves_nonempty, hdisj, rfl⟩
        · simp [subtrees, leaves_mem_subtrees]
        · simp [subtrees]
      · obtain ⟨u, p, hu, hp, hune, hwu, hup⟩ := ihl hl hwl heq
        exact ⟨u, p, by simp [subtrees, hu], by simp [subtrees, hp], hune, hwu, hup⟩
    · by_cases heq : w = r.leaves
      · subst heq
        refine ⟨l.leaves, l.leaves ∪ r.leaves, ?_, ?_, l.leaves_nonempty, hdisj.symm,
          Finset.union_comm _ _⟩
        · simp [subtrees, leaves_mem_subtrees]
        · simp [subtrees]
      · obtain ⟨u, p, hu, hp, hune, hwu, hup⟩ := ihr hr hwr heq
        exact ⟨u, p, by simp [subtrees, hu], by simp [subtrees, hp], hune, hwu, hup⟩

variable [Fintype V]

/-- All sides of a binary leaf tree: each subtree leaf set and its complement. -/
def sides (t : BinTree V) : Finset (Finset V) :=
  t.subtrees ∪ t.subtrees.image compl

/-- A binary leaf tree on `V` gives a compatible split system. -/
def toSplitSystem (t : BinTree V) (ht : t.DisjointSubtrees) (hcov : t.leaves = Finset.univ) :
    SplitSystem V where
  sides := t.sides
  univ_mem := by
    rw [← hcov]
    exact Finset.mem_union_left _ t.leaves_mem_subtrees
  empty_mem := by
    refine Finset.mem_union_right _ ?_
    refine Finset.mem_image.mpr ⟨t.leaves, t.leaves_mem_subtrees, ?_⟩
    rw [hcov, Finset.compl_univ]
  singleton_mem := fun v => by
    have hv : v ∈ t.leaves := by
      rw [hcov]
      exact Finset.mem_univ v
    exact Finset.mem_union_left _ (singleton_mem_subtrees hv)
  compl_mem := by
    intro s hs
    simp only [sides, Finset.mem_union, Finset.mem_image] at hs ⊢
    rcases hs with hs | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
    · rw [compl_compl]
      exact Or.inl hu
  compatible := by
    intro s₁ hs₁ s₂ hs₂
    simp only [sides, Finset.mem_union, Finset.mem_image] at hs₁ hs₂
    rcases hs₁ with h₁ | ⟨u₁, hu₁, rfl⟩ <;> rcases hs₂ with h₂ | ⟨u₂, hu₂, rfl⟩
    · rcases subtrees_laminar ht s₁ h₁ s₂ h₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases subtrees_laminar ht s₁ h₁ u₂ hu₂ with h | h | h
      · exact Or.inr (Or.inr (Or.inl (disjoint_compl_right_of_subset h)))
      · refine Or.inr (Or.inr (Or.inr ?_))
        ext x
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ u₂
        · exact Or.inl (h hx)
        · exact Or.inr hx
      · exact Or.inl (subset_compl_of_disjoint h)
    · rcases subtrees_laminar ht u₁ hu₁ s₂ h₂ with h | h | h
      · refine Or.inr (Or.inr (Or.inr ?_))
        ext x
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ u₁
        · exact Or.inr (h hx)
        · exact Or.inl hx
      · exact Or.inr (Or.inr (Or.inl (disjoint_compl_right_of_subset h).symm))
      · exact Or.inr (Or.inl (subset_compl_of_disjoint h.symm))
    · rcases subtrees_laminar ht u₁ hu₁ u₂ hu₂ with h | h | h
      · exact Or.inr (Or.inl (Finset.compl_subset_compl.mpr h))
      · exact Or.inl (Finset.compl_subset_compl.mpr h)
      · refine Or.inr (Or.inr (Or.inr ?_))
        ext x
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ u₁
        · exact Or.inr (Finset.disjoint_left.mp h hx)
        · exact Or.inl hx

/-- The split system of a binary leaf tree obeys the binary split axiom. -/
theorem hasBinarySplit (t : BinTree V) (ht : t.DisjointSubtrees) (hcov : t.leaves = Finset.univ) :
    HasBinarySplit (t.toSplitSystem ht hcov) := by
  intro s hs hcard
  change s ∈ t.sides at hs
  simp only [sides, Finset.mem_union, Finset.mem_image] at hs
  rcases hs with hs | ⟨w, hw, rfl⟩
  · obtain ⟨u, v, hu, hv, hune, hvne, huv, heq⟩ := subtrees_splitTwo ht hs hcard
    exact ⟨u, v, Finset.mem_union_left _ hu, Finset.mem_union_left _ hv, hune, hvne, huv, heq⟩
  · have hwne : w ≠ t.leaves := by
      intro heq
      rw [heq, hcov, Finset.compl_univ, Finset.card_empty] at hcard
      omega
    obtain ⟨u, p, hu, hp, hune, hwu, hup⟩ := exists_sibling_parent ht hw hwne
    by_cases hpuniv : p = Finset.univ
    · have hweq : wᶜ = u := by
        ext x
        have hmem : x ∈ w ∪ u := by
          rw [hup, hpuniv]
          exact Finset.mem_univ x
        simp only [Finset.mem_compl, Finset.mem_union] at hmem ⊢
        constructor
        · intro hxw
          rcases hmem with hxw' | hxu
          · exact absurd hxw' hxw
          · exact hxu
        · intro hxu hxw
          exact Finset.disjoint_left.mp hwu hxw hxu
      rw [hweq] at hcard ⊢
      obtain ⟨a, b, ha, hb, hane, hbne, hab, heq⟩ := subtrees_splitTwo ht hu hcard
      exact ⟨a, b, Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, hane, hbne, hab, heq⟩
    · have hpcne : (pᶜ).Nonempty := by
        by_contra hne
        have he : pᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hp' : p = Finset.univ := by
          simpa using congrArg compl he
        exact hpuniv hp'
      have hup_disj : Disjoint u pᶜ :=
        disjoint_compl_right_of_subset (by rw [← hup]; exact Finset.subset_union_right)
      have hup_eq : u ∪ pᶜ = wᶜ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_compl, ← hup]
        constructor
        · rintro (hxu | hxp) hxw
          · exact Finset.disjoint_left.mp hwu hxw hxu
          · exact hxp (Or.inl hxw)
        · intro hxw
          by_cases hxu : x ∈ u
          · exact Or.inl hxu
          · exact Or.inr fun h => by
              rcases h with hxw' | hxu'
              · exact hxw hxw'
              · exact hxu hxu'
      refine ⟨u, pᶜ, Finset.mem_union_left _ hu,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        hune, hpcne, hup_disj, hup_eq⟩

/-- A binary leaf tree on `V` gives a binary split system. -/
def toBinarySplitSystem (t : BinTree V) (ht : t.DisjointSubtrees)
    (hcov : t.leaves = Finset.univ) : BinarySplitSystem V :=
  BinarySplitSystem.ofSplitTwo (t.toSplitSystem ht hcov) (t.hasBinarySplit ht hcov)

/-- A binary leaf tree with a maximum of `2 ^ L` leaves has a binary hierarchy of maximum depth `3 * L`. -/
theorem rebalance_root (t : BinTree V) (ht : t.DisjointSubtrees)
    (hcov : t.leaves = Finset.univ) (L : ℕ) (hcard : Fintype.card V ≤ 2 ^ L) :
    BalHierarchy t.sides (3 * L) Finset.univ := by
  have hne : Nonempty V := by
    obtain ⟨v, _⟩ := t.leaves_nonempty
    exact ⟨v⟩
  exact TreeBalance.rebalance_root (t.toBinarySplitSystem ht hcov) L hne hcard

end BinTree

end BinTreeModel

#print axioms rebalance_one_boundary
#print axioms rebalance_two_boundary
#print axioms rebalance_root
#print axioms SplitSystem.centroid_of_splitTwo
#print axioms SplitSystem.median_of_splitTwo
#print axioms BinTree.rebalance_root

end TreeBalance
