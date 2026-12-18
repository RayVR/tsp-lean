import LevelBand
import SplitHeights
import PrunedSplits

/-!
# A separator from a deficit in the sum of radii

Give each split copy one unit of length.
Each copy gives one group at one level of the rooted tree.
A vertex of radius b can meet at most 2b level boundaries.
At some level the boundary size is below the threshold for the group count.
After their removal, the distance between vertices in different groups exceeds the sum of their radii.
-/

namespace HalfCuts
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The separator coefficient follows the preserved pruning deficit. -/
theorem tree_separator (e : ℕ) (he : 0 < e) (he2 : e ≤ 2)
    (M : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (hdef : 2 * ∑ i, b i < e * M.card) :
    ∃ J : Type, ∃ _ : Fintype J, 2 ≤ Fintype.card J ∧ ∃ A : J → Finset V,
      (∀ j, (A j).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ d ∈ A j, b a + b d < lengthSum M a d) ∧
      Fintype.card V - ∑ j, (A j).card < e * (Fintype.card J - 1) := by
  obtain ⟨r, c, L, hsum, hr, hz, hl, haff⟩ :=
    pruned_splits e he he2 M b hm hdef
  have hroot : ∀ S ∈ L, S.Nonempty ∧ r ∉ S :=
    fun S hS => ⟨(hz S hS).1, (hz S hS).2.1⟩
  let h := lengthSum L r
  have ht : ∑ t ∈ range L.card, (levelBand h c t).card <
      ∑ t ∈ range L.card, e * (levelCuts L t).card := by
    rw [← mul_sum, levelCuts_card_sum]
    exact (total_band h c L.card).trans_lt hsum
  obtain ⟨t, _, hband⟩ := exists_lt_of_sum_lt ht
  let J := Option ↥(levelCuts L t)
  let A : J → Finset V
    | none => univ.filter fun a => h a + c a ≤ t
    | some S => S.val.filter fun a => t + c a < h a
  have hcard : Fintype.card J = (levelCuts L t).card + 1 := by
    dsimp [J]
    rw [Fintype.card_option, Fintype.card_coe]
  have hdist (i j : J) (hij : i ≠ j) (a : V) (ha : a ∈ A i) (d : V)
      (hd : d ∈ A j) : b a + b d < lengthSum M a d := by
    by_contra! hle
    have had := haff a d hle
    cases i with
    | none =>
      cases j with
      | none => exact hij rfl
      | some S =>
        have h₁ := (mem_filter.mp ha).2
        have h₂ := (mem_filter.mp hd).2
        have htri : h d ≤ h a + lengthSum L a d := lengthSum_triangle L r a d
        omega
    | some S =>
      cases j with
      | none =>
        have h₁ := (mem_filter.mp ha).2
        have h₂ := (mem_filter.mp hd).2
        have htri : h a ≤ h d + lengthSum L d a := lengthSum_triangle L r d a
        rw [length_symm L d a] at htri
        omega
      | some T =>
        have hne : S.val ≠ T.val := fun e => hij (congrArg some (Subtype.ext e))
        have hdisj : Disjoint S.val T.val :=
          levelCuts_pairwise_disjoint hl t S.val S.property T.val T.property hne
        obtain ⟨haS, h₁⟩ := mem_filter.mp ha
        obtain ⟨hdT, h₂⟩ := mem_filter.mp hd
        have hnot : d ∉ S.val := fun h' => disjoint_left.mp hdisj h' hdT
        have hbound : h a + h d ≤ lengthSum L a d + 2 * t :=
          levelCuts_distance hroot hl S.property haS hnot
        omega
  have hcutspos : 0 < (levelCuts L t).card := by
    by_contra! hzero
    have hzcard : (levelCuts L t).card = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hzcard, mul_zero] at hband
    omega
  refine ⟨J, inferInstance, by rw [hcard]; omega, A, ?_, ?_, hdist, ?_⟩
  · rintro (_ | S)
    · exact ⟨r, mem_filter.mpr ⟨mem_univ _, by simp [h, hr, lengthSum, across]⟩⟩
    · obtain ⟨a, ha, hzero⟩ := (hz S.val (levelCuts_mem S.property)).2.2
      have hta : t < h a := (levelCuts_depth (i := a) hroot hl t).mpr ⟨S.val, S.property, ha⟩
      exact ⟨a, mem_filter.mpr ⟨ha, by simpa [hzero] using hta⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro a hai haj
    have habs := hdist i j hij a hai a haj
    simp [lengthSum, across] at habs
  · have hcov : ∀ a, a ∈ levelBand h c t ∨ ∃ j, a ∈ A j := by
      intro a
      by_cases hrange : h a + c a ≤ t
      · exact .inr ⟨none, mem_filter.mpr ⟨mem_univ _, hrange⟩⟩
      by_cases hnear : h a ≤ t + c a
      · exact .inl (mem_filter.mpr ⟨mem_univ _, hnear, by omega⟩)
      have ht' : t < h a := by omega
      obtain ⟨S, hS, ha⟩ := (levelCuts_depth (i := a) hroot hl t).mp ht'
      exact .inr ⟨some ⟨S, hS⟩, mem_filter.mpr ⟨ha, by omega⟩⟩
    have hle := cover_count A (levelBand h c t) hcov
    rw [hcard]
    simp only [Nat.add_sub_cancel]
    omega

#print axioms tree_separator

end
end HalfCuts
