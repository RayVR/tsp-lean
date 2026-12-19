import FractionalCuts
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-!
# Tight partition changes

Tight coarsenings preserve the recursive cycle-cut test. A tight merge preserves and reflects it.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The set is a union of parts of `P`. -/
def IsPartUnion (P : Finpartition (univ : Finset V)) (S : Finset V) : Prop :=
  ∀ A ∈ P.parts, A ⊆ S ∨ Disjoint A S

/-- Every tight union of at least two parts has a disjoint tight split. -/
def HasCycleCuts (x : V → V → ℝ) (P : Finpartition (univ : Finset V)) : Prop :=
  ∀ S, IsTightCut x S → IsPartUnion P S → S ∉ P.parts →
    ∃ A B, IsTightCut x A ∧ IsTightCut x B ∧
      IsPartUnion P A ∧ IsPartUnion P B ∧ Disjoint A B ∧ A ∪ B = S

private theorem tight_sdiff_pair {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S T : Finset V} (hS : IsTightCut x S) (hT : IsTightCut x T)
    (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty) :
    IsTightCut x (S \ T) ∧ IsTightCut x (T \ S) := by
  have hSTp : S \ T ≠ univ := by
    obtain ⟨v, hv⟩ := hTS
    have hvT := (mem_sdiff.mp hv).1
    have hvS := (mem_sdiff.mp hv).2
    intro h
    have : v ∈ S \ T := h.symm ▸ mem_univ v
    exact hvS (mem_sdiff.mp this).1
  have hTSp : T \ S ≠ univ := by
    obtain ⟨v, hv⟩ := hST
    have hvS := (mem_sdiff.mp hv).1
    have hvT := (mem_sdiff.mp hv).2
    intro h
    have : v ∈ T \ S := h.symm ▸ mem_univ v
    exact hvT (mem_sdiff.mp this).1
  have hloST := hx.subtour (S \ T) hST hSTp
  have hloTS := hx.subtour (T \ S) hTS hTSp
  have hcross : 0 ≤ crossWeight x (S ∩ T) (S ∪ T)ᶜ := by
    unfold crossWeight
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => hx.nonneg u v
  have hpos := posimodularity hx.symm S T
  constructor
  · exact ⟨hST, hSTp, by linarith [hS.2.2, hT.2.2]⟩
  · exact ⟨hTS, hTSp, by linarith [hS.2.2, hT.2.2]⟩

/-- Overlapping strict tight decompositions can be made disjoint. -/
theorem exists_disjoint_tight_split {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S A B : Finset V} (hA : IsTightCut x A) (hB : IsTightCut x B)
    (hAS : A ≠ S) (hBS : B ≠ S) (hAB : A ∪ B = S) :
    ∃ C D, IsTightCut x C ∧ IsTightCut x D ∧
      Disjoint C D ∧ C ∪ D = S := by
  have hAnB : (A \ B).Nonempty := by
    rw [sdiff_nonempty]
    intro h
    apply hBS
    rw [← hAB]
    exact (union_eq_right.mpr h).symm
  have hBnA : (B \ A).Nonempty := by
    rw [sdiff_nonempty]
    intro h
    apply hAS
    rw [← hAB]
    exact (union_eq_left.mpr h).symm
  have hC := (tight_sdiff_pair hx hA hB hAnB hBnA).1
  refine ⟨A \ B, B, hC, hB, ?_, ?_⟩
  · exact disjoint_left.mpr fun v hv hBv => (mem_sdiff.mp hv).2 hBv
  · ext v
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨hvA, _⟩ | hvB)
      · exact hAB ▸ mem_union_left B hvA
      · exact hAB ▸ mem_union_right A hvB
    · intro hvS
      rcases mem_union.mp (hAB ▸ hvS) with hvA | hvB
      · by_cases hvB : v ∈ B
        · exact Or.inr hvB
        · exact Or.inl ⟨hvA, hvB⟩
      · exact Or.inr hvB

/-- Every nonsingleton tight shore is the union of two strict tight shores. -/
def HasStrictCycleCuts (x : V → V → ℝ) : Prop :=
  ∀ S, IsTightCut x S → 1 < S.card →
    ∃ A B, IsTightCut x A ∧ IsTightCut x B ∧ A ≠ S ∧ B ≠ S ∧ A ∪ B = S

private theorem singleton_part_union (S : Finset V) :
    IsPartUnion (⊥ : Finpartition (univ : Finset V)) S := by
  intro A hA
  rw [Finpartition.mem_bot_iff] at hA
  obtain ⟨a, _, rfl⟩ := hA
  by_cases ha : a ∈ S
  · exact Or.inl (singleton_subset_iff.mpr ha)
  · exact Or.inr (disjoint_singleton_left.mpr ha)

/-- The singleton partition test is the strict cycle-cut definition. -/
theorem cycleCuts_singleton_iff {x : V → V → ℝ} (hx : SubtourFeasible x) :
    HasCycleCuts x (⊥ : Finpartition (univ : Finset V)) ↔ HasStrictCycleCuts x := by
  constructor
  · intro h S hS hScard
    have hn : S ∉ (⊥ : Finpartition (univ : Finset V)).parts := by
      intro hmem
      rw [Finpartition.mem_bot_iff] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      subst S
      simp at hScard
    obtain ⟨A, B, hA, hB, _, _, hd, hAB⟩ :=
      h S hS (singleton_part_union S) hn
    refine ⟨A, B, hA, hB, ?_, ?_, hAB⟩
    · intro hAS
      subst A
      obtain ⟨v, hv⟩ := hB.1
      exact (disjoint_left.mp hd) (hAB ▸ mem_union_right S hv) hv
    · intro hBS
      subst B
      obtain ⟨v, hv⟩ := hA.1
      exact (disjoint_left.mp hd) hv (hAB ▸ mem_union_left S hv)
  · intro h S hS _ hn
    have hScard : 1 < S.card := by
      have hpos := hS.1.card_pos
      by_contra hle
      have hcard : S.card = 1 := by omega
      obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
      apply hn
      rw [Finpartition.mem_bot_iff]
      exact ⟨a, mem_univ a, rfl⟩
    obtain ⟨A, B, hA, hB, hAS, hBS, hAB⟩ := h S hS hScard
    obtain ⟨C, D, hC, hD, hd, hCD⟩ :=
      exists_disjoint_tight_split hx hA hB hAS hBS hAB
    exact ⟨C, D, hC, hD, singleton_part_union C,
      singleton_part_union D, hd, hCD⟩

private theorem part_union_part (P : Finpartition (univ : Finset V))
    {A : Finset V} (hA : A ∈ P.parts) : IsPartUnion P A := by
  intro B hB
  by_cases h : B = A
  · exact Or.inl (h ▸ Subset.rfl)
  · exact Or.inr (P.disjoint hB hA h)

private theorem part_union_union (P : Finpartition (univ : Finset V))
    {A B : Finset V} (hA : IsPartUnion P A) (hB : IsPartUnion P B) :
    IsPartUnion P (A ∪ B) := by
  intro C hC
  rcases hA C hC with hCA | hCA
  · exact Or.inl (hCA.trans subset_union_left)
  rcases hB C hC with hCB | hCB
  · exact Or.inl (hCB.trans subset_union_right)
  · exact Or.inr (disjoint_union_right.mpr ⟨hCA, hCB⟩)

private theorem part_union_sdiff (P : Finpartition (univ : Finset V))
    {A B : Finset V} (hA : IsPartUnion P A) (hB : IsPartUnion P B) :
    IsPartUnion P (A \ B) := by
  intro C hC
  rcases hA C hC with hCA | hCA
  · rcases hB C hC with hCB | hCB
    · exact Or.inr (disjoint_left.mpr fun v hvC hv =>
        (mem_sdiff.mp hv).2 (hCB hvC))
    · exact Or.inl fun v hv => mem_sdiff.mpr ⟨hCA hv,
        fun hvB => (disjoint_left.mp hCB) hv hvB⟩
  · exact Or.inr (hCA.mono_right sdiff_subset)

private theorem merge_union_iff
    (P Q : Finpartition (univ : Finset V)) {X Y S : Finset V}
    (hparts : Q.parts = insert (X ∪ Y) ((P.parts.erase X).erase Y)) :
    IsPartUnion Q S ↔ IsPartUnion P S ∧
      ((X ∪ Y) ⊆ S ∨ Disjoint (X ∪ Y) S) := by
  constructor
  · intro h
    have hU := h (X ∪ Y) (by rw [hparts]; simp)
    refine ⟨?_, hU⟩
    intro A hA
    by_cases hAX : A = X
    · subst A
      exact hU.imp (subset_trans subset_union_left) (Disjoint.mono_left subset_union_left)
    by_cases hAY : A = Y
    · subst A
      exact hU.imp (subset_trans subset_union_right) (Disjoint.mono_left subset_union_right)
    apply h A
    rw [hparts]
    simp [hA, hAX, hAY]
  · rintro ⟨h, hU⟩ A hA
    rw [hparts] at hA
    rcases mem_insert.mp hA with rfl | hA
    · exact hU
    · exact h A (mem_erase.mp (mem_erase.mp hA).2).2

private theorem tight_union_of_split {x : V → V → ℝ} (hx : SubtourFeasible x)
    {A B U : Finset V}
    (hB : IsTightCut x B) (hU : IsTightCut x U)
    (hdAB : Disjoint A B) (hAU : (A \ U).Nonempty)
    (hBU : (B ∩ U).Nonempty) :
    IsTightCut x (B ∪ U) := by
  have hBc := isTightCut_compl hx.symm hB
  have hleft : (Bᶜ \ U).Nonempty := by
    obtain ⟨v, hv⟩ := hAU
    refine ⟨v, mem_sdiff.mpr ⟨mem_compl.mpr ?_, (mem_sdiff.mp hv).2⟩⟩
    exact fun hvB => (disjoint_left.mp hdAB) (mem_sdiff.mp hv).1 hvB
  have hright : (U \ Bᶜ).Nonempty := by
    obtain ⟨v, hv⟩ := hBU
    have hv' := mem_inter.mp hv
    exact ⟨v, mem_sdiff.mpr ⟨hv'.2, by simp [hv'.1]⟩⟩
  have ht := (tight_sdiff_pair hx hBc hU hleft hright).1
  have heq : Bᶜ \ U = (B ∪ U)ᶜ := by ext; simp
  rw [heq] at ht
  simpa using isTightCut_compl hx.symm ht

private def respectedParts (Q : Finpartition (univ : Finset V)) (A : Finset V) :=
  Q.parts.filter fun U => U ⊆ A ∨ Disjoint U A

private noncomputable def tightSplits (x : V → V → ℝ) (S : Finset V) := by
  classical
  exact (univ.powerset ×ˢ univ.powerset).filter fun p =>
    IsTightCut x p.1 ∧ IsTightCut x p.2 ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S

private theorem other_part_union (Q : Finpartition (univ : Finset V))
    {S A B : Finset V} (hSQ : IsPartUnion Q S) (hAQ : IsPartUnion Q A)
    (hd : Disjoint A B) (hAB : A ∪ B = S) : IsPartUnion Q B := by
  intro U hU
  rcases hSQ U hU with hUS | hUS
  · rcases hAQ U hU with hUA | hUA
    · exact Or.inr (Disjoint.mono_left hUA hd)
    · left
      intro v hvU
      rcases mem_union.mp (hAB ▸ hUS hvU) with hvA | hvB
      · exact ((disjoint_left.mp hUA) hvU hvA).elim
      · exact hvB
  · exact Or.inr (hUS.mono_right (by rw [← hAB]; exact subset_union_right))

private theorem exists_aligned_split {x : V → V → ℝ} (hx : SubtourFeasible x)
    (Q : Finpartition (univ : Finset V))
    (htight : ∀ U ∈ Q.parts, IsTightCut x U)
    {S A B : Finset V} (hSQ : IsPartUnion Q S)
    (hSn : S ∉ Q.parts) (hA : IsTightCut x A) (hB : IsTightCut x B)
    (hdAB : Disjoint A B) (hAB : A ∪ B = S) :
    ∃ C D, IsTightCut x C ∧ IsTightCut x D ∧ IsPartUnion Q C ∧
      IsPartUnion Q D ∧ Disjoint C D ∧ C ∪ D = S := by
  classical
  have hcandidates : (tightSplits x S).Nonempty := by
    refine ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_,
      mem_powerset.mpr ?_⟩, hA, hB, hdAB, hAB⟩⟩
    · exact fun v _ => mem_univ v
    · exact fun v _ => mem_univ v
  obtain ⟨p, hp, hmax⟩ := exists_max_image (tightSplits x S)
    (fun p => (respectedParts Q p.1).card) hcandidates
  rcases mem_filter.mp hp with ⟨_, hpA, hpB, hpdisj, hpAB⟩
  have hpAQ : IsPartUnion Q p.1 := by
    intro U hU
    by_contra hbad
    have hUn : U ∉ respectedParts Q p.1 := fun hmem =>
      hbad (mem_filter.mp hmem).2
    have hnot : ¬ (U ⊆ p.1 ∨ Disjoint U p.1) := by
      intro h
      exact hUn (mem_filter.mpr ⟨hU, h⟩)
    have hUS : U ⊆ S := by
      rcases hSQ U hU with hUS | hUS
      · exact hUS
      · apply (hnot (Or.inr (hUS.mono_right ?_))).elim
        rw [← hpAB]
        exact subset_union_left
    have hUpA : (U ∩ p.1).Nonempty := by
      obtain ⟨z, hzU, hzA⟩ := not_disjoint_iff.mp (not_or.mp hnot).2
      exact ⟨z, mem_inter.mpr ⟨hzU, hzA⟩⟩
    have hUpB : (U ∩ p.2).Nonempty := by
      obtain ⟨z, hzU, hzA⟩ := not_subset.mp (not_or.mp hnot).1
      rcases mem_union.mp (hpAB ▸ hUS hzU) with hzA' | hzB
      · exact (hzA hzA').elim
      · exact ⟨z, mem_inter.mpr ⟨hzU, hzB⟩⟩
    have hSU : (S \ U).Nonempty := by
      rw [sdiff_nonempty]
      intro hsub
      apply hSn
      have heq : S = U := Subset.antisymm hsub hUS
      exact heq.symm ▸ hU
    obtain ⟨v, hv⟩ := hSU
    obtain ⟨hvS, hvU⟩ := mem_sdiff.mp hv
    have hUt := htight U hU
    rcases mem_union.mp (hpAB ▸ hvS) with hvA | hvB
    · have hAout : (p.1 \ U).Nonempty := ⟨v, mem_sdiff.mpr ⟨hvA, hvU⟩⟩
      have hUout : (U \ p.1).Nonempty := by
        obtain ⟨z, hz⟩ := hUpB
        obtain ⟨hzU, hzB⟩ := mem_inter.mp hz
        exact ⟨z, mem_sdiff.mpr ⟨hzU, fun hzA =>
          (disjoint_left.mp hpdisj) hzA hzB⟩⟩
      have hC := (tight_sdiff_pair hx hpA hUt hAout hUout).1
      have hD := tight_union_of_split hx hpB hUt hpdisj hAout
        (by simpa [inter_comm] using hUpB)
      let q : Finset V × Finset V := (p.1 \ U, p.2 ∪ U)
      have hqdisj : Disjoint q.1 q.2 := by
        apply disjoint_left.mpr
        intro z hzC hzD
        rcases mem_union.mp hzD with hzB | hzU
        · exact (disjoint_left.mp hpdisj) (mem_sdiff.mp hzC).1 hzB
        · exact (mem_sdiff.mp hzC).2 hzU
      have hqunion : q.1 ∪ q.2 = S := by
        ext z
        simp only [q, mem_union, mem_sdiff]
        constructor
        · rintro (⟨hzA, _⟩ | hzB | hzU)
          · exact hpAB ▸ mem_union_left p.2 hzA
          · exact hpAB ▸ mem_union_right p.1 hzB
          · exact hUS hzU
        · intro hzS
          rcases mem_union.mp (hpAB ▸ hzS) with hzA | hzB
          · by_cases hzU : z ∈ U
            · exact Or.inr (Or.inr hzU)
            · exact Or.inl ⟨hzA, hzU⟩
          · exact Or.inr (Or.inl hzB)
      have hqmem : q ∈ tightSplits x S := by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩,
          hC, hD, hqdisj, hqunion⟩
        · exact fun z _ => mem_univ z
        · exact fun z _ => mem_univ z
      have hgrow : respectedParts Q p.1 ⊂ respectedParts Q q.1 := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro T hT
          obtain ⟨hTQ, hTres⟩ := mem_filter.mp hT
          have hTU : T ≠ U := fun h => hUn (h ▸ hT)
          have hdTU := Q.disjoint hTQ hU hTU
          apply mem_filter.mpr
          refine ⟨hTQ, ?_⟩
          rcases hTres with hTA | hTA
          · left
            intro z hzT
            exact mem_sdiff.mpr ⟨hTA hzT,
              fun hzU => (disjoint_left.mp hdTU) hzT hzU⟩
          · exact Or.inr (hTA.mono_right sdiff_subset)
        · intro heq
          apply hUn
          rw [heq]
          exact mem_filter.mpr ⟨hU, Or.inr disjoint_sdiff⟩
      exact (not_lt_of_ge (hmax q hqmem)) (card_lt_card hgrow)
    · have hBout : (p.2 \ U).Nonempty := ⟨v, mem_sdiff.mpr ⟨hvB, hvU⟩⟩
      have hUout : (U \ p.2).Nonempty := by
        obtain ⟨z, hz⟩ := hUpA
        obtain ⟨hzU, hzA⟩ := mem_inter.mp hz
        exact ⟨z, mem_sdiff.mpr ⟨hzU, fun hzB =>
          (disjoint_left.mp hpdisj) hzA hzB⟩⟩
      have hD := (tight_sdiff_pair hx hpB hUt hBout hUout).1
      have hC := tight_union_of_split hx hpA hUt hpdisj.symm hBout
        (by simpa [inter_comm] using hUpA)
      let q : Finset V × Finset V := (p.1 ∪ U, p.2 \ U)
      have hqdisj : Disjoint q.1 q.2 := by
        apply disjoint_left.mpr
        intro z hzC hzD
        rcases mem_union.mp hzC with hzA | hzU
        · exact (disjoint_left.mp hpdisj) hzA (mem_sdiff.mp hzD).1
        · exact (mem_sdiff.mp hzD).2 hzU
      have hqunion : q.1 ∪ q.2 = S := by
        ext z
        simp only [q, mem_union, mem_sdiff]
        constructor
        · rintro ((hzA | hzU) | ⟨hzB, _⟩)
          · exact hpAB ▸ mem_union_left p.2 hzA
          · exact hUS hzU
          · exact hpAB ▸ mem_union_right p.1 hzB
        · intro hzS
          rcases mem_union.mp (hpAB ▸ hzS) with hzA | hzB
          · exact Or.inl (Or.inl hzA)
          · by_cases hzU : z ∈ U
            · exact Or.inl (Or.inr hzU)
            · exact Or.inr ⟨hzB, hzU⟩
      have hqmem : q ∈ tightSplits x S := by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩,
          hC, hD, hqdisj, hqunion⟩
        · exact fun z _ => mem_univ z
        · exact fun z _ => mem_univ z
      have hgrow : respectedParts Q p.1 ⊂ respectedParts Q q.1 := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro T hT
          obtain ⟨hTQ, hTres⟩ := mem_filter.mp hT
          have hTU : T ≠ U := fun h => hUn (h ▸ hT)
          have hdTU := Q.disjoint hTQ hU hTU
          apply mem_filter.mpr
          refine ⟨hTQ, ?_⟩
          rcases hTres with hTA | hTA
          · exact Or.inl (hTA.trans subset_union_left)
          · exact Or.inr (disjoint_union_right.mpr ⟨hTA, hdTU⟩)
        · intro heq
          apply hUn
          rw [heq]
          exact mem_filter.mpr ⟨hU, Or.inl subset_union_right⟩
      exact (not_lt_of_ge (hmax q hqmem)) (card_lt_card hgrow)
  exact ⟨p.1, p.2, hpA, hpB, hpAQ,
    other_part_union Q hSQ hpAQ hpdisj hpAB, hpdisj, hpAB⟩

/-- The cycle-cut test passes from a fine partition to a tight coarsening. -/
theorem cycleCuts_of_refines {x : V → V → ℝ} (hx : SubtourFeasible x)
    (P Q : Finpartition (univ : Finset V)) (hPQ : P ≤ Q)
    (htight : ∀ U ∈ Q.parts, IsTightCut x U)
    (hP : HasCycleCuts x P) : HasCycleCuts x Q := by
  intro S hS hSQ hSn
  have hSP : IsPartUnion P S := by
    intro A hA
    obtain ⟨U, hU, hAU⟩ := hPQ hA
    rcases hSQ U hU with hUS | hUS
    · exact Or.inl (hAU.trans hUS)
    · exact Or.inr (Disjoint.mono_left hAU hUS)
  have hSnP : S ∉ P.parts := by
    intro hmem
    obtain ⟨U, hU, hSU⟩ := hPQ hmem
    rcases hSQ U hU with hUS | hUS
    · have heq : S = U := Subset.antisymm hSU hUS
      exact hSn (heq ▸ hU)
    · obtain ⟨v, hv⟩ := hS.1
      exact (disjoint_left.mp hUS) (hSU hv) hv
  obtain ⟨A, B, hA, hB, _, _, hd, hAB⟩ := hP S hS hSP hSnP
  exact exists_aligned_split hx Q htight hSQ hSn hA hB hd hAB

/-- A merge of two tight parts with a tight union preserves and reflects the cycle-cut test. -/
theorem cycleCuts_merge_iff {x : V → V → ℝ} (hx : SubtourFeasible x)
    (P Q : Finpartition (univ : Finset V)) (X Y : Finset V)
    (hparts : Q.parts = insert (X ∪ Y) ((P.parts.erase X).erase Y))
    (hX : X ∈ P.parts) (hY : Y ∈ P.parts) (hXY : X ≠ Y)
    (htight : ∀ A ∈ P.parts, IsTightCut x A)
    (hU : IsTightCut x (X ∪ Y)) :
    HasCycleCuts x Q ↔ HasCycleCuts x P := by
  have hdXY : Disjoint X Y := P.disjoint hX hY hXY
  have hXt := htight X hX
  have hYt := htight Y hY
  have hXU : X ⊆ X ∪ Y := subset_union_left
  have hYU : Y ⊆ X ∪ Y := subset_union_right
  constructor
  · intro hQ S hSt hSP hSnP
    have hXS := hSP X hX
    have hYS := hSP Y hY
    by_cases hc : (X ∪ Y) ⊆ S ∨ Disjoint (X ∪ Y) S
    · have hSQ : IsPartUnion Q S := (merge_union_iff P Q hparts).2 ⟨hSP, hc⟩
      by_cases hSnQ : S ∈ Q.parts
      · have hSU : S = X ∪ Y := by
          rw [hparts] at hSnQ
          rcases mem_insert.mp hSnQ with h | h
          · exact h
          · exact (hSnP (mem_erase.mp (mem_erase.mp h).2).2).elim
        subst S
        exact ⟨X, Y, hXt, hYt, part_union_part P hX,
          part_union_part P hY, hdXY, rfl⟩
      · obtain ⟨A, B, hAt, hBt, hAQ, hBQ, hd, hAB⟩ := hQ S hSt hSQ hSnQ
        exact ⟨A, B, hAt, hBt, (merge_union_iff P Q hparts).1 hAQ |>.1,
          (merge_union_iff P Q hparts).1 hBQ |>.1, hd, hAB⟩
    · have hcase :
          (X ⊆ S ∧ Disjoint Y S) ∨ (Y ⊆ S ∧ Disjoint X S) := by
        rcases hXS with hXS | hXS <;> rcases hYS with hYS | hYS
        · exact (hc (Or.inl (union_subset hXS hYS))).elim
        · exact Or.inl ⟨hXS, hYS⟩
        · exact Or.inr ⟨hYS, hXS⟩
        · exact (hc (Or.inr (disjoint_union_left.mpr ⟨hXS, hYS⟩))).elim
      rcases hcase with hcase | hcase
      · have hSU : (S \ (X ∪ Y)).Nonempty := by
          rw [sdiff_nonempty]
          intro hsub
          apply hSnP
          have heq : S = X := Subset.antisymm (fun v hvS => by
            rcases mem_union.mp (hsub hvS) with hvX | hvY
            · exact hvX
            · exact (disjoint_left.mp hcase.2) hvY hvS |>.elim) hcase.1
          exact heq ▸ hX
        have hUS : ((X ∪ Y) \ S).Nonempty := by
          obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hY
          exact ⟨v, mem_sdiff.mpr ⟨hYU hv, fun hvS =>
            (disjoint_left.mp hcase.2) hv hvS⟩⟩
        have hT := (tight_sdiff_pair hx hSt hU hSU hUS).1
        refine ⟨X, S \ (X ∪ Y), hXt, hT, part_union_part P hX,
          part_union_sdiff P hSP (part_union_union P
            (part_union_part P hX) (part_union_part P hY)), ?_, ?_⟩
        · exact disjoint_left.mpr fun v hvX hv => (mem_sdiff.mp hv).2 (hXU hvX)
        · ext v
          simp only [mem_union, mem_sdiff]
          constructor
          · rintro (hvX | ⟨hvS, _⟩)
            · exact hcase.1 hvX
            · exact hvS
          · intro hvS
            by_cases hvX : v ∈ X
            · exact Or.inl hvX
            · right
              refine ⟨hvS, ?_⟩
              intro hvU
              rcases hvU with hvX' | hvY
              · exact hvX hvX'
              · exact (disjoint_left.mp hcase.2) hvY hvS
      · have hSU : (S \ (X ∪ Y)).Nonempty := by
          rw [sdiff_nonempty]
          intro hsub
          apply hSnP
          have heq : S = Y := Subset.antisymm (fun v hvS => by
            rcases mem_union.mp (hsub hvS) with hvX | hvY
            · exact (disjoint_left.mp hcase.2) hvX hvS |>.elim
            · exact hvY) hcase.1
          exact heq ▸ hY
        have hUS : ((X ∪ Y) \ S).Nonempty := by
          obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hX
          exact ⟨v, mem_sdiff.mpr ⟨hXU hv, fun hvS =>
            (disjoint_left.mp hcase.2) hv hvS⟩⟩
        have hT := (tight_sdiff_pair hx hSt hU hSU hUS).1
        refine ⟨Y, S \ (X ∪ Y), hYt, hT, part_union_part P hY,
          part_union_sdiff P hSP (part_union_union P
            (part_union_part P hX) (part_union_part P hY)), ?_, ?_⟩
        · exact disjoint_left.mpr fun v hvY hv => (mem_sdiff.mp hv).2 (hYU hvY)
        · ext v
          simp only [mem_union, mem_sdiff]
          constructor
          · rintro (hvY | ⟨hvS, _⟩)
            · exact hcase.1 hvY
            · exact hvS
          · intro hvS
            by_cases hvY : v ∈ Y
            · exact Or.inl hvY
            · right
              refine ⟨hvS, ?_⟩
              intro hvU
              rcases hvU with hvX | hvY'
              · exact (disjoint_left.mp hcase.2) hvX hvS
              · exact hvY hvY'
  · intro hP
    apply cycleCuts_of_refines hx P Q
    · intro A hA
      by_cases hAX : A = X
      · exact ⟨X ∪ Y, by rw [hparts]; simp, hAX ▸ subset_union_left⟩
      by_cases hAY : A = Y
      · exact ⟨X ∪ Y, by rw [hparts]; simp, hAY ▸ subset_union_right⟩
      exact ⟨A, by rw [hparts]; simp [hA, hAX, hAY], Subset.rfl⟩
    · intro A hA
      rw [hparts] at hA
      rcases mem_insert.mp hA with rfl | hA
      · exact hU
      · exact htight A (mem_erase.mp (mem_erase.mp hA).2).2
    · exact hP

/-- A terminal partition with no tight pair union fails the cycle-cut test. -/
theorem not_cycleCuts_of_no_tight_pair {x : V → V → ℝ} (hx : SubtourFeasible x)
    (P : Finpartition (univ : Finset V))
    (htight : ∀ A ∈ P.parts, IsTightCut x A)
    (hcard : 3 ≤ P.parts.card)
    (hpairs : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
      ¬ IsTightCut x (A ∪ B)) : ¬ HasCycleCuts x P := by
  classical
  intro hcycle
  let candidates := P.parts.powerset.filter fun L =>
    2 ≤ L.card ∧ IsTightCut x (L.biUnion id)
  have hparts : P.parts.Nonempty := by
    exact card_pos.mp (by omega)
  obtain ⟨Z, hZ⟩ := hparts
  have hZt := htight Z hZ
  have hcomp : (P.parts.erase Z).biUnion id = Zᶜ := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hAe, hvA⟩ := mem_biUnion.mp hv
      have hA := (mem_erase.mp hAe).2
      have hAZ := (mem_erase.mp hAe).1
      exact mem_compl.mpr fun hvZ =>
        hAZ (P.eq_of_mem_parts hA hZ hvA hvZ)
    · intro hv
      obtain ⟨A, hA, hvA⟩ := P.exists_mem (mem_univ v)
      have hAZ : A ≠ Z := by
        intro h
        exact (mem_compl.mp hv) (h ▸ hvA)
      exact mem_biUnion.mpr ⟨A, mem_erase.mpr ⟨hAZ, hA⟩, hvA⟩
  have hcandidates : candidates.Nonempty := by
    refine ⟨P.parts.erase Z, mem_filter.mpr ⟨mem_powerset.mpr (erase_subset Z P.parts), ?_⟩⟩
    constructor
    · rw [card_erase_of_mem hZ]
      omega
    · rw [hcomp]
      exact isTightCut_compl hx.symm hZt
  obtain ⟨L, hLc, hmin⟩ :=
    exists_min_image candidates (fun L : Finset (Finset V) => L.card) hcandidates
  have hLsub : L ⊆ P.parts := mem_powerset.mp (mem_filter.mp hLc).1
  have hLcard : 2 ≤ L.card := (mem_filter.mp hLc).2.1
  have hLt : IsTightCut x (L.biUnion id) := (mem_filter.mp hLc).2.2
  have hLunion : IsPartUnion P (L.biUnion id) := by
    intro A hA
    by_cases hAL : A ∈ L
    · exact Or.inl (subset_biUnion_of_mem id hAL)
    · right
      rw [disjoint_left]
      intro v hvA hvU
      obtain ⟨B, hBL, hvB⟩ := mem_biUnion.mp hvU
      have hB := hLsub hBL
      have hAB : A ≠ B := fun h => hAL (h ▸ hBL)
      exact (disjoint_left.mp (P.disjoint hA hB hAB)) hvA hvB
  have hLnpart : L.biUnion id ∉ P.parts := by
    intro hU
    obtain ⟨A, hAL, B, hBL, hAB⟩ := one_lt_card.mp (by omega : 1 < L.card)
    have hA := hLsub hAL
    have hB := hLsub hBL
    obtain ⟨v, hvA⟩ := P.nonempty_of_mem_parts hA
    have hvU : v ∈ L.biUnion id := mem_biUnion.mpr ⟨A, hAL, hvA⟩
    have hAU : A = L.biUnion id := P.eq_of_mem_parts hA hU hvA hvU
    obtain ⟨w, hwB⟩ := P.nonempty_of_mem_parts hB
    have hwU : w ∈ L.biUnion id := mem_biUnion.mpr ⟨B, hBL, hwB⟩
    have hBU : B = L.biUnion id := P.eq_of_mem_parts hB hU hwB hwU
    exact hAB (hAU.trans hBU.symm)
  obtain ⟨A, B, hAt, hBt, hAP, hBP, hdAB, hAB⟩ :=
    hcycle (L.biUnion id) hLt hLunion hLnpart
  let LA := L.filter fun C => C ⊆ A
  let LB := L.filter fun C => C ⊆ B
  have hLAunion : LA.biUnion id = A := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨C, hCLA, hvC⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hCLA).2 hvC
    · intro v hvA
      have hvU : v ∈ L.biUnion id := by
        rw [← hAB]
        exact mem_union_left B hvA
      obtain ⟨C, hCL, hvC⟩ := mem_biUnion.mp hvU
      have hC := hLsub hCL
      rcases hAP C hC with hCA | hCA
      · exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hCL, hCA⟩, hvC⟩
      · exact ((disjoint_left.mp hCA) hvC hvA).elim
  have hLBunion : LB.biUnion id = B := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨C, hCLB, hvC⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hCLB).2 hvC
    · intro v hvB
      have hvU : v ∈ L.biUnion id := by
        rw [← hAB]
        exact mem_union_right A hvB
      obtain ⟨C, hCL, hvC⟩ := mem_biUnion.mp hvU
      have hC := hLsub hCL
      rcases hBP C hC with hCB | hCB
      · exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hCL, hCB⟩, hvC⟩
      · exact ((disjoint_left.mp hCB) hvC hvB).elim
  have hLAn : LA.Nonempty := by
    obtain ⟨v, hvA⟩ := hAt.1
    rw [← hLAunion] at hvA
    obtain ⟨C, hCLA, _⟩ := mem_biUnion.mp hvA
    exact ⟨C, hCLA⟩
  have hLBn : LB.Nonempty := by
    obtain ⟨v, hvB⟩ := hBt.1
    rw [← hLBunion] at hvB
    obtain ⟨C, hCLB, _⟩ := mem_biUnion.mp hvB
    exact ⟨C, hCLB⟩
  have hLAdisj : Disjoint LA LB := by
    rw [disjoint_left]
    intro C hCLA hCLB
    obtain ⟨v, hvC⟩ := P.nonempty_of_mem_parts (hLsub (mem_filter.mp hCLA).1)
    exact (disjoint_left.mp hdAB) ((mem_filter.mp hCLA).2 hvC)
      ((mem_filter.mp hCLB).2 hvC)
  have hLAproper : LA.card < L.card := by
    have hLAsub : LA ⊆ L := filter_subset _ _
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hLAsub, ?_⟩
    obtain ⟨C, hCLB⟩ := hLBn
    intro h
    have hCL : C ∈ L := (filter_subset _ _) hCLB
    have hCLA : C ∈ LA := by rw [h]; exact hCL
    exact (disjoint_left.mp hLAdisj) hCLA hCLB
  have hLBproper : LB.card < L.card := by
    have hLBsub : LB ⊆ L := filter_subset _ _
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hLBsub, ?_⟩
    obtain ⟨C, hCLA⟩ := hLAn
    intro h
    have hCL : C ∈ L := (filter_subset _ _) hCLA
    have hCLB : C ∈ LB := by rw [h]; exact hCL
    exact (disjoint_left.mp hLAdisj) hCLA hCLB
  have hLAcard : LA.card = 1 := by
    have hnot : ¬ 2 ≤ LA.card := by
      intro htwo
      have hmem : LA ∈ candidates := by
        apply mem_filter.mpr
        exact ⟨mem_powerset.mpr ((filter_subset _ _).trans hLsub),
          htwo, hLAunion ▸ hAt⟩
      exact (not_lt_of_ge (hmin LA hmem)) hLAproper
    have hpos := hLAn.card_pos
    omega
  have hLBcard : LB.card = 1 := by
    have hnot : ¬ 2 ≤ LB.card := by
      intro htwo
      have hmem : LB ∈ candidates := by
        apply mem_filter.mpr
        exact ⟨mem_powerset.mpr ((filter_subset _ _).trans hLsub),
          htwo, hLBunion ▸ hBt⟩
      exact (not_lt_of_ge (hmin LB hmem)) hLBproper
    have hpos := hLBn.card_pos
    omega
  obtain ⟨X, hLA⟩ := card_eq_one.mp hLAcard
  obtain ⟨Y, hLB⟩ := card_eq_one.mp hLBcard
  have hXL : X ∈ L := by
    have : X ∈ LA := by simp [hLA]
    exact (mem_filter.mp this).1
  have hYL : Y ∈ L := by
    have : Y ∈ LB := by simp [hLB]
    exact (mem_filter.mp this).1
  have hXY : X ≠ Y := by
    intro h
    subst Y
    have hXLA : X ∈ LA := by simp [hLA]
    have hXLB : X ∈ LB := by simp [hLB]
    exact (disjoint_left.mp hLAdisj) hXLA hXLB
  have hAeq : A = X := by
    rw [← hLAunion, hLA]
    simp
  have hBeq : B = Y := by
    rw [← hLBunion, hLB]
    simp
  apply hpairs X (hLsub hXL) Y (hLsub hYL) hXY
  rw [← hAeq, ← hBeq, hAB]
  exact hLt

/-- Every partition with two parts passes the cycle-cut test. -/
theorem cycleCuts_of_card_eq_two {x : V → V → ℝ}
    (P : Finpartition (univ : Finset V)) (hcard : P.parts.card = 2) :
    HasCycleCuts x P := by
  intro S hS hSP hSn
  obtain ⟨A, B, hAB, hparts⟩ := card_eq_two.mp hcard
  have hA : A ∈ P.parts := by rw [hparts]; simp
  have hB : B ∈ P.parts := by rw [hparts]; simp
  have hcover : A ∪ B = univ := by
    have h := P.biUnion_parts
    rw [hparts] at h
    simpa using h
  rcases hSP A hA with hAS | hAS <;> rcases hSP B hB with hBS | hBS
  · apply (hS.2.1 (Subset.antisymm (by simp) ?_)).elim
    rw [← hcover]
    exact union_subset hAS hBS
  · have heq : S = A := by
      apply Subset.antisymm
      · intro v hvS
        rcases mem_union.mp (hcover.symm ▸ mem_univ v) with hvA | hvB
        · exact hvA
        · exact ((disjoint_left.mp hBS) hvB hvS).elim
      · exact hAS
    exact (hSn (heq ▸ hA)).elim
  · have heq : S = B := by
      apply Subset.antisymm
      · intro v hvS
        rcases mem_union.mp (hcover.symm ▸ mem_univ v) with hvA | hvB
        · exact ((disjoint_left.mp hAS) hvA hvS).elim
        · exact hvB
      · exact hBS
    exact (hSn (heq ▸ hB)).elim
  · obtain ⟨v, hvS⟩ := hS.1
    rcases mem_union.mp (hcover.symm ▸ mem_univ v) with hvA | hvB
    · exact ((disjoint_left.mp hAS) hvA hvS).elim
    · exact ((disjoint_left.mp hBS) hvB hvS).elim

/-- A failed tight coarsening disproves the strict cycle-cut property. -/
theorem not_strictCycleCuts_of_partition {x : V → V → ℝ}
    (hx : SubtourFeasible x) (P : Finpartition (univ : Finset V))
    (htight : ∀ U ∈ P.parts, IsTightCut x U)
    (hfail : ¬ HasCycleCuts x P) : ¬ HasStrictCycleCuts x := by
  intro hstrict
  have hsingle : HasCycleCuts x (⊥ : Finpartition (univ : Finset V)) :=
    (cycleCuts_singleton_iff hx).2 hstrict
  exact hfail (cycleCuts_of_refines hx (⊥ : Finpartition (univ : Finset V)) P
    (bot_le : (⊥ : Finpartition (univ : Finset V)) ≤ P) htight hsingle)

/-- A terminal tight partition with no tight pair union disproves the strict test. -/
theorem not_strictCycleCuts_of_no_tight_pair {x : V → V → ℝ}
    (hx : SubtourFeasible x) (P : Finpartition (univ : Finset V))
    (htight : ∀ U ∈ P.parts, IsTightCut x U) (hcard : 3 ≤ P.parts.card)
    (hpairs : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
      ¬ IsTightCut x (A ∪ B)) : ¬ HasStrictCycleCuts x :=
  not_strictCycleCuts_of_partition hx P htight
    (not_cycleCuts_of_no_tight_pair hx P htight hcard hpairs)

end

end FractionalCuts
