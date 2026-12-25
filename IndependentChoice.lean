import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Independent choices of vectors from a family of sets

Rado's rank criterion gives an independent choice from each set.
A maximal tight family that excludes one index determines a valid choice there.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical

variable {I V : Type} [Fintype I] {K : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

omit [Fintype I] [FiniteDimensional K V] in
private theorem sub_sum (U : I → Submodule K V) (S T : Finset I) :
    (S ∩ T).sup U ≤ S.sup U ⊓ T.sup U :=
  le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)

omit [Fintype I] in
private theorem tight_union (U : I → Submodule K V)
    (h : ∀ S : Finset I, S.card ≤ finrank K ↥(S.sup U)) {S T : Finset I}
    (hs : S.card = finrank K ↥(S.sup U)) (ht : T.card = finrank K ↥(T.sup U)) :
    (S ∪ T).card = finrank K ↥((S ∪ T).sup U) := by
  have h₁ := Submodule.finrank_mono (sub_sum U S T)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (S.sup U) (T.sup U)
  have h₃ := card_union_add_card_inter S T
  have h₄ := h (S ∩ T)
  have h₅ := h (S ∪ T)
  rw [sup_union] at h₅ ⊢
  omega

private theorem fix_vector (A : I → Set V)
    (h : ∀ S : Finset I, S.card ≤ finrank K ↥(S.sup fun i => Submodule.span K (A i))) (i : I) :
    ∃ v ∈ A i, ∀ S : Finset I,
      S.card ≤ finrank K ↥(S.sup fun j => Submodule.span K (if j = i then {v} else A j)) := by
  let U (j) := Submodule.span K (A j)
  let F := univ.filter fun S : Finset I => i ∉ S ∧ S.card = finrank K ↥(S.sup U)
  have mem (S : Finset I) : S ∈ F ↔ i ∉ S ∧ S.card = finrank K ↥(S.sup U) := by simp [F]
  have hn : F.Nonempty := ⟨∅, (mem ∅).mpr (by simp)⟩
  obtain ⟨T,hT,hmax⟩ := F.exists_max_image card hn
  obtain ⟨hi,ht⟩ := (mem T).mp hT
  have hx : ¬ A i ⊆ ↑(T.sup U : Submodule K V) := by
    intro he
    have hle : U i ≤ T.sup U := Submodule.span_le.mpr he
    have hh : (insert i T).card ≤ finrank K ↥((insert i T).sup U) := h _
    rw [card_insert_of_not_mem hi,sup_insert,sup_eq_right.mpr hle] at hh
    omega
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hx
  refine ⟨v,hv,?_⟩
  let W (j) := Submodule.span K (if j = i then {v} else A j)
  have same (S : Finset I) (hs : i ∉ S) : S.sup W = S.sup U := by
    refine sup_congr rfl fun j hj => ?_
    simp only [W,U,if_neg (show j ≠ i from fun he => hs (he ▸ hj))]
  intro S
  change S.card ≤ finrank K ↥(S.sup W)
  by_cases hsi : i ∈ S
  · let B := S.erase i
    have hb : i ∉ B := not_mem_erase _ _
    have he : S = insert i B := (insert_erase hsi).symm
    rw [he,card_insert_of_not_mem hb,sup_insert,same B hb]
    have hsub : finrank K ↥(B.sup U) ≤ finrank K ↥(W i ⊔ B.sup U) :=
      Submodule.finrank_mono le_sup_right
    have hB : B.card ≤ finrank K ↥(B.sup U) := h B
    by_cases ht' : B.card = finrank K ↥(B.sup U)
    · have hu : T ∪ B ∈ F := (mem _).mpr
        ⟨fun hu => (mem_union.mp hu).elim hi hb,tight_union U h ht ht'⟩
      have heq : T = T ∪ B := eq_of_subset_of_card_le subset_union_left (hmax _ hu)
      have hbt : B ⊆ T := subset_union_right.trans (subset_of_eq heq.symm)
      have hlt : B.sup U < W i ⊔ B.sup U := by
        refine lt_iff_le_not_le.mpr ⟨le_sup_right, ?_⟩
        intro hl
        apply hv'
        have hwi : v ∈ W i := Submodule.subset_span (by simp)
        exact (sup_mono (f := U) hbt) ((le_sup_left.trans hl) hwi)
      exact ht'.symm ▸ Submodule.finrank_lt_finrank_of_lt hlt
    omega
  rw [same S hsi]
  exact h S

/-- If each subfamily spans at least its cardinality, select independent representatives. -/
theorem independent_choice (A : I → Set V)
    (h : ∀ S : Finset I, S.card ≤ finrank K ↥(S.sup fun i => Submodule.span K (A i))) :
    ∃ v : I → V, (∀ i, v i ∈ A i) ∧ LinearIndependent K v := by
  suffices aux : ∀ T : Finset I, ∀ B : I → Set V,
      (∀ S : Finset I, S.card ≤ finrank K ↥(S.sup fun i => Submodule.span K (B i))) →
      (∀ i ∉ T, ∃ x, B i = {x}) →
      ∃ v : I → V, (∀ i, v i ∈ B i) ∧ LinearIndependent K v by
    exact aux univ A h (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro B hr hs
    choose v hv using fun i => hs i (by simp)
    refine ⟨v,fun i => by simp [hv],linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
    apply (hr univ).trans
    apply Submodule.finrank_mono
    refine Finset.sup_le fun i _ => ?_
    rw [hv]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
  | @insert i T _ ih =>
    intro B hr hs
    obtain ⟨x,hx,hx'⟩ := fix_vector B hr i
    have hw (j) (hj : j ∉ T) : ∃ y, (if j = i then {x} else B j) = {y} := by
      split
      · exact ⟨x,rfl⟩
      rename_i hji
      exact hs j (by simp [hji,hj])
    obtain ⟨v,hv,hi⟩ := ih _ hx' hw
    refine ⟨v,fun j => ?_,hi⟩
    by_cases he : j = i
    · subst j
      have : v i = x := by simpa using hv i
      exact this.symm ▸ hx
    simpa [he] using hv j

#print axioms independent_choice

end RailBridge.Pairs
