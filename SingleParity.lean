import CutCopy

/-!
# Minimum number of copies for two nested cuts

Each end region must have odd size after the copies.
The middle region must have even size.
-/

namespace OddMatching
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- One copy in each region with incorrect parity gives a minimum. -/
theorem nested_parity (S T : Finset V) (hS : S.Nonempty) (hT : T ≠ univ) (hST : S ⊆ T) :
    ∃ D : Finset V, Even (Fintype.card V + D.card) ∧
      Odd (S.card + (D ∩ S).card) ∧ Odd (T.card + (D ∩ T).card) ∧
      D.card = (S.card + 1) % 2 + (T \ S).card % 2 + (Tᶜ.card + 1) % 2 := by
  have hs := card_pos.mpr hS
  have ht : 0 < Tᶜ.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa using hT))
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (by omega : (S.card+1)%2 ≤ S.card)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (by omega : (T \ S).card%2 ≤ (T \ S).card)
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (by omega : (Tᶜ.card+1)%2 ≤ Tᶜ.card)
  have hBS : Disjoint B S := disjoint_of_subset_left hB disjoint_sdiff.symm
  have hCT : Disjoint C T := disjoint_left.mpr fun _ hv h => (mem_compl.mp (hC hv)) h
  have hAB : A ∪ B ⊆ T := union_subset (hA.trans hST) (hB.trans sdiff_subset)
  have hiS : (A ∪ B ∪ C) ∩ S = A := by
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp hBS,
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_right hST hCT)]
    simp
  have hiT : (A ∪ B ∪ C) ∩ T = A ∪ B := by
    rw [union_inter_distrib_right,inter_eq_left.mpr hAB,
      disjoint_iff_inter_eq_empty.mp hCT, union_empty]
  refine ⟨A ∪ B ∪ C, ?_⟩
  rw [hiS,hiT,card_union_of_disjoint (disjoint_of_subset_left hAB hCT.symm),
    card_union_of_disjoint (disjoint_of_subset_left hA hBS.symm)]
  have hsum := card_add_card_compl T
  have hsd := card_sdiff_add_card_eq_card hST
  simp only [Nat.even_iff,Nat.odd_iff]
  omega

theorem minimum_copies (S T D : Finset V) (hST : S ⊆ T)
    (hn : Even (Fintype.card V + D.card))
    (hs : Odd (S.card + (D ∩ S).card)) (ht : Odd (T.card + (D ∩ T).card)) :
    (S.card + 1) % 2 + (T \ S).card % 2 + (Tᶜ.card + 1) % 2 ≤ D.card := by
  have hinter : D ∩ S ⊆ D ∩ T := inter_subset_inter (by rfl) hST
  have hleft := card_le_card hinter
  have hright : (D ∩ T).card ≤ D.card := card_le_card inter_subset_left
  have hsum := card_add_card_compl T
  have hsd := card_sdiff_add_card_eq_card hST
  rw [Nat.even_iff] at hn
  rw [Nat.odd_iff] at hs ht
  omega

theorem single_parity (S : Finset V) (hS : S.Nonempty) (hproper : S ≠ univ) :
    ∃ D : Finset V, D.card ≤ 2 ∧ Even (Fintype.card V + D.card) ∧
      Odd (S.card + (D ∩ S).card) := by
  obtain ⟨D,hn,hs,_,hd⟩ := nested_parity S S hS hproper (Subset.refl _)
  simp at hd
  exact ⟨D,by omega,hn,hs⟩

#print axioms nested_parity
#print axioms minimum_copies
#print axioms single_parity
end OddMatching
