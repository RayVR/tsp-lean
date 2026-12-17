import ReducedTrees

open Finset

namespace HalfCuts

private def separators {V : Type} [DecidableEq V]
    (M : Multiset (Finset V)) (a b : V) : Finset (Finset V) :=
  M.toFinset.filter fun S => (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)

private def orient {V : Type} [Fintype V] [DecidableEq V]
    (a : V) (S : Finset V) : Finset V :=
  if a ∈ S then S else Sᶜ

private lemma lengthSum_eq_separators {V : Type} [DecidableEq V]
    (M : Multiset (Finset V)) (a b : V) :
    lengthSum M a b = ∑ S ∈ separators M a b, M.count S := by
  unfold lengthSum separators
  rw [Finset.sum_multiset_map_count]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [across, ha, hb]

private lemma orient_injective {V : Type} [Fintype V] [DecidableEq V]
    (r a : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, r ∉ S) :
    Set.InjOn (orient a) M.toFinset := by
  intro S hS T hT heq
  have hSM : S ∈ M := Multiset.mem_toFinset.mp hS
  have hTM : T ∈ M := Multiset.mem_toFinset.mp hT
  by_cases haS : a ∈ S <;> by_cases haT : a ∈ T
  · simpa [orient, haS, haT] using heq
  · have heq' : S = Tᶜ := by simpa [orient, haS, haT] using heq
    have hr : r ∈ Tᶜ := Finset.mem_compl.mpr (hm T hTM)
    rw [← heq'] at hr
    exact (hm S hSM hr).elim
  · have heq' : Sᶜ = T := by simpa [orient, haS, haT] using heq
    have hr : r ∈ Sᶜ := Finset.mem_compl.mpr (hm S hSM)
    rw [heq'] at hr
    exact (hm T hTM hr).elim
  · have heq' : Sᶜ = Tᶜ := by simpa [orient, haS, haT] using heq
    exact compl_injective heq'

private lemma orient_chain {V : Type} [Fintype V] [DecidableEq V]
    (M : Multiset (Finset V))
    (hc : ∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (a b : V) {S T : Finset V}
    (hS : S ∈ separators M a b) (hT : T ∈ separators M a b) :
    orient a S ⊆ orient a T ∨ orient a T ⊆ orient a S := by
  have hSM : S ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hS).1
  have hTM : T ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hT).1
  rcases (Finset.mem_filter.mp hS).2 with ⟨haS, hbS⟩ | ⟨haS, hbS⟩ <;>
    rcases (Finset.mem_filter.mp hT).2 with ⟨haT, hbT⟩ | ⟨haT, hbT⟩
  · rcases hc S hSM T hTM with hd | hST | hTS
    · exact ((Finset.disjoint_left.mp hd) haS haT).elim
    · exact Or.inl (by simpa [orient, haS, haT] using hST)
    · exact Or.inr (by simpa [orient, haS, haT] using hTS)
  · rcases hc S hSM T hTM with hd | hST | hTS
    · left
      simp only [orient, if_pos haS, if_neg haT]
      intro v hv
      exact Finset.mem_compl.mpr ((Finset.disjoint_left.mp hd) hv)
    · exact (haT (hST haS)).elim
    · exact (hbS (hTS hbT)).elim
  · rcases hc S hSM T hTM with hd | hST | hTS
    · right
      simp only [orient, if_neg haS, if_pos haT]
      intro v hv
      exact Finset.mem_compl.mpr ((Finset.disjoint_left.mp hd.symm) hv)
    · exact (hbT (hST hbS)).elim
    · exact (haS (hTS haT)).elim
  · rcases hc S hSM T hTM with hd | hST | hTS
    · exact ((Finset.disjoint_left.mp hd) hbS hbT).elim
    · right
      simpa [orient, haS, haT] using Finset.compl_subset_compl.mpr hST
    · left
      simpa [orient, haS, haT] using Finset.compl_subset_compl.mpr hTS

theorem depth_range {V : Type} [Fintype V] [DecidableEq V] {k d : ℕ}
    (r : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, r ∉ S)
    (hc : ∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hd : ∀ S ∈ M, d < S.card ∧ d < Sᶜ.card)
    (hcount : ∀ S, M.count S < k) (a b : V) :
    lengthSum M a b ≤ (Fintype.card V - d - (d+1)) * k := by
  let D := separators M a b
  have hinj : Set.InjOn (fun S : Finset V => (orient a S).card) D := by
    intro S hS T hT hcard
    change (orient a S).card = (orient a T).card at hcard
    have hchain := orient_chain M hc a b hS hT
    have horient : orient a S = orient a T := by
      rcases hchain with hST | hTS
      · exact Finset.eq_of_subset_of_card_le hST (by omega)
      · exact (Finset.eq_of_subset_of_card_le hTS (by omega)).symm
    exact orient_injective r a M hm
      (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hT).1 horient
  have hrange :
      Finset.image (fun S : Finset V => (orient a S).card) D ⊆
        Finset.Ico (d+1) (Fintype.card V - d) := by
    intro n hn
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hn
    have hh := hd S (Multiset.mem_toFinset.mp (mem_filter.mp hS).1)
    rw [card_compl] at hh
    rw [Finset.mem_Ico]
    unfold orient
    split
    · omega
    rw [card_compl]
    omega
  have hDcard := card_le_card hrange
  rw [Finset.card_image_iff.mpr hinj, Nat.card_Ico] at hDcard
  rw [lengthSum_eq_separators]
  calc
    _ ≤ ∑ _S ∈ D, k := sum_le_sum fun S _ => (hcount S).le
    _ = D.card * k := by simp
    _ ≤ _ := Nat.mul_le_mul_right k hDcard

theorem tree_diameter {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (r : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ r ∉ S)
    (hc : ∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hcount : ∀ S, M.count S < 2 * k) (a b : V) :
    lengthSum M a b ≤ (Fintype.card V - 1) * (2 * k) := by
  exact depth_range (d := 0) r M (fun S hS => (hm S hS).2) hc
    (fun S hS => ⟨card_pos.mpr (hm S hS).1,
      card_pos.mpr ⟨r,mem_compl.mpr (hm S hS).2⟩⟩) hcount a b

end HalfCuts

#print axioms HalfCuts.tree_diameter
