import NodeCharge
import BranchCount

/-!
# The total cost of the nonzero remainders
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {L : Multiset (Finset V)} {r : V}

theorem splitSide_large (hm : ∀ S ∈ L, large S) {A : Finset V} (ha : A ∈ splitSides L) :
    large A := by
  rcases splitSide_mem_or_compl_mem ha with h | h
  · exact hm _ h
  have hc := hm _ h
  exact ⟨by simpa using hc.2,hc.1⟩

/-- Each split supplies two shores. The bound cannot decrease with more copies. -/
theorem all_shore_slack (hu : TripleWeights U) (hm : ∀ S ∈ L, large S) :
    ∑ A ∈ splitSides L, shoreSlack U A ≤ totalSpare U L := by
  have ins (A : Finset V) (F : Finset (Finset V)) (ha : large A) :
      ∑ S ∈ insert A F, shoreSlack U S ≤ shoreSlack U A + ∑ S ∈ F, shoreSlack U S := by
    by_cases h : A ∈ F
    · rw [insert_eq_of_mem h]
      exact le_add_of_nonneg_left (shoreSlack_nonneg hu ha)
    rw [sum_insert h]
  induction L using Multiset.induction_on with
  | empty => simp [splitSides,totalSpare]
  | cons A L ih =>
    have ha := hm A (Multiset.mem_cons_self _ _)
    have hc : large Aᶜ := ⟨ha.2,by simpa using ha.1⟩
    have he : splitSides (A ::ₘ L) = insert A (insert Aᶜ (splitSides L)) := by
      ext
      simp only [splitSides,Multiset.toFinset_cons,image_insert,mem_union,mem_insert]
      tauto
    have hsum : totalSpare U (A ::ₘ L) = spare U A + totalSpare U L := by
      simp [totalSpare]
    rw [he,hsum,← shoreSlack_sum hu,add_assoc]
    refine (ins _ _ ha).trans (add_le_add le_rfl ?_)
    exact (ins _ _ hc).trans (add_le_add le_rfl (ih (fun S h => hm S (Multiset.mem_cons_of_mem h))))

theorem direction_slack (hu : TripleWeights U) (hm : ∀ S ∈ L, large S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    ∑ B ∈ splitCells L, ∑ A ∈ cellDirs L B, shoreSlack U A ≤ totalSpare U L := by
  have hd : (splitCells L : Set (Finset V)).PairwiseDisjoint (cellDirs L) :=
    fun _ hB _ hC => distinct_cells_dirs_disjoint hl hB hC
  have hsub : (splitCells L).biUnion (cellDirs L) ⊆ splitSides L := by
    intro A hA
    obtain ⟨B,_,h⟩ := mem_biUnion.mp hA
    exact cellDirs_subset_splitSides L B h
  rw [← sum_biUnion hd]
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun A hA _ => shoreSlack_nonneg hu (splitSide_large hm hA))).trans (all_shore_slack hu hm)

private theorem cells_separated (L : Multiset (Finset V))
    (B : Finset V) (hB : B ∈ splitCells L) (C : Finset V) (hC : C ∈ splitCells L)
    (i : V) (hi : i ∈ B) (j : V) (hj : j ∈ C) (h : lengthSum L i j = 0) : B = C := by
  obtain ⟨a,rfl⟩ := mem_splitCells_iff.mp hB
  obtain ⟨b,rfl⟩ := mem_splitCells_iff.mp hC
  rw [← splitCell_eq_of_mem hi,← splitCell_eq_of_mem hj]
  exact (splitCell_eq_of_mem (mem_splitCell.mpr h)).symm

/-- The count of active labels is the sum of the counts in the cells. -/
theorem cell_filter_sum (L : Multiset (Finset V)) (p : V → Prop) [DecidablePred p] :
    ∑ B ∈ splitCells L, ((B.filter p).card : ℝ) = (univ.filter p).card := by
  have hd : (splitCells L : Set (Finset V)).PairwiseDisjoint (fun B => B.filter p) :=
    fun _ hB _ hC hne => (splitCells_disjoint hB hC hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [← Nat.cast_sum,← card_biUnion hd]
  have h := filter_biUnion (splitCells L) id p
  rw [splitCells_cover] at h
  rw [h]
  rfl

/-- All node charges together bound the number of nonzero leaf remainders.
This estimate applies at each denominator. -/
theorem all_node_charges (hu : TripleWeights U) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) :
    ((univ.filter fun i => ¬ k ∣ q i).card : ℝ) ≤
      weigh U (triError k q (lengthSum L)) + totalSpare U L +
        ∑ B ∈ splitCells L, if 3 ≤ (cellDirs L B).card then 2 * ((cellDirs L B).card : ℝ) / 3 else 0 := by
  have hs : ∀ S ∈ L, large S := fun S hS => (hm _ hS).1
  have hb := sum_le_sum (s := splitCells L) (fun B hB =>
    node_charge hu hk (length_symm L) he
      (fun _ hi _ hj => splitCells_inside_zero hB hi hj) rfl
      (cellDirs_nonempty hm hL hB)
      (fun _ h => splitSide_large hs (mem_cellDirs.mp h).1)
      (fun _ h => (mem_cellDirs.mp h).2.1)
      (fun _ h _ h' => cellDirs_pairwise_disjoint hl hB h h')
      (cellDirs_cover hB)
      (fun _ hi _ _ h => cellDirs_length_identity hB hi (fun A hA h' => h A hA h'.1 h'.2)))
  rw [cell_filter_sum,sum_add_distrib,sum_add_distrib] at hb
  exact hb.trans (add_le_add (add_le_add
    (medianError_sum hu k q _ (length_symm L) (fun i => by simp [lengthSum,across])
      _ (cells_separated L)) (direction_slack hu hs hl)) le_rfl)

/-- For each positive denominator, the median count depends only on
the error, the split slack and the number of terminal sides. -/
theorem terminal_charges (hu : TripleWeights U) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) :
    ((univ.filter fun i => ¬ k ∣ q i).card : ℝ) ≤
      weigh U (triError k q (lengthSum L)) + totalSpare U L +
        2 * (((terminalSides L).card : ℝ) - 2) := by
  refine (all_node_charges hu hk q hm hl hL he).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 2 * (branchExcess L : ℝ) := by
      unfold branchExcess
      rw [Nat.cast_sum, mul_sum]
      apply sum_le_sum
      intro B _
      split_ifs with h
      · rw [Nat.cast_sub (show 2 ≤ (cellDirs L B).card by omega)]
        have hh : (3 : ℝ) ≤ (cellDirs L B).card := by exact_mod_cast h
        push_cast
        linarith
      positivity
    _ ≤ _ := by
      have h := Nat.cast_le (α := ℝ) |>.mpr (branch_count hm hl hL)
      rw [Nat.cast_sub (terminalSides_two_le hm hl hL),Nat.cast_ofNat] at h
      linarith


#print axioms all_node_charges
#print axioms terminal_charges
end
end HalfCuts
