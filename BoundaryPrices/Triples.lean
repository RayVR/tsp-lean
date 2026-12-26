import BoundaryPrices.ManyEdges
import ComponentBorders

/-!
# Two triples of ports

Each of the six indices selects four ends for the more frequent color.
A binary label can divide those ends equally for at most four indices.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {E : Type} [DecidableEq E] {T U B L : Finset E}

/-- Select the two minority ends in one triple. The index is the remaining end. -/
def major (T U : Finset E) (i : E) : Finset E :=
  if i ∈ T then insert i U else insert i T

theorem major_card (ht : T.card = 3) (hu : U.card = 3)
    (hd : Disjoint T U) (i : E) : (major T U i).card = 4 := by
  unfold major
  split_ifs with h
  · rw [card_insert_of_not_mem (disjoint_left.mp hd h),hu]
  rw [card_insert_of_not_mem h,ht]

theorem major_subset {i : E} (hi : i ∈ T ∪ U) : major T U i ⊆ T ∪ U := by
  unfold major
  split_ifs
  · exact insert_subset hi subset_union_right
  exact insert_subset hi subset_union_left

private theorem count_triple (T U L : Finset E) (hd : Disjoint T U) :
    (T.filter fun i => (insert i U ∩ L).card = 2).card =
    if (U ∩ L).card = 1 then (T ∩ L).card
    else if (U ∩ L).card = 2 then (T \ L).card else 0 := by
  have hc (i : E) (hi : i ∈ T) : (insert i U ∩ L).card =
      if i ∈ L then (U ∩ L).card + 1 else (U ∩ L).card := by
    have hne := disjoint_left.mp hd hi
    by_cases hil : i ∈ L
    · rw [if_pos hil,insert_inter_of_mem hil,card_insert_of_not_mem (by simp [hne])]
    rw [if_neg hil,insert_inter_of_not_mem hil]
  by_cases h1 : (U ∩ L).card = 1
  · rw [if_pos h1]
    congr 1
    ext i
    by_cases hi : i ∈ T
    · simp [hi,hc _ hi,h1]
    simp [hi]
  rw [if_neg h1]
  by_cases h2 : (U ∩ L).card = 2
  · rw [if_pos h2]
    congr 1
    ext i
    by_cases hi : i ∈ T
    · simp [hi,hc _ hi,h2]
    simp [hi]
  rw [if_neg h2,card_eq_zero]
  apply eq_empty_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨ht,hi⟩ := mem_filter.mp hi
  rw [hc _ ht] at hi
  split_ifs at hi <;> omega

/-- For each binary label at the six ports, at most four choices permit a split. -/
theorem major_four (ht : T.card = 3) (hu : U.card = 3)
    (hd : Disjoint T U) (L : Finset E) :
    ((T ∪ U).filter fun i => (major T U i ∩ L).card = 2).card ≤ 4 := by
  let P (i : E) := (major T U i ∩ L).card = 2
  have ha : T.filter P = T.filter fun i => (insert i U ∩ L).card = 2 :=
    filter_congr fun i hi => by simp [P,major,hi]
  have hb : U.filter P = U.filter fun i => (insert i T ∩ L).card = 2 :=
    filter_congr fun i hi => by simp [P,major,disjoint_left.mp hd.symm hi]
  have hdis : Disjoint (T.filter P) (U.filter P) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  change ((T ∪ U).filter P).card ≤ 4
  rw [filter_union,card_union_of_disjoint hdis,ha,hb,count_triple _ _ _ hd,
    count_triple _ _ _ hd.symm]
  have h1 := card_sdiff_add_card_inter T L
  have h2 := card_sdiff_add_card_inter U L
  split_ifs <;> omega

#print axioms major_four

end
end RailBridge.ShorePrice
