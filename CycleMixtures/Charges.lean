import StarFrequency

/-!
# Component charges after free edges

Give each component of a row at least one unit of mass.
Each part of the free edges can pay for at most one component.
A specified part need not pay.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {w : V → ℝ}

/-- The vertex weights pay at least one unit on each component of the row. -/
def Covers (g : E → V × V) (X : Finset E) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ A ∈ (clusters g X univ).parts, 1 ≤ ∑ v ∈ A, w v

private theorem part_sub {A : Finset V} (ha : A ∈ (clusters g X univ).parts)
    (h : D ⊆ X) {v : V} (hv : v ∈ A) :
    (clusters g D univ).part v ⊆ A := by
  have eq := (clusters g X univ).part_eq_of_mem ha hv
  intro u hu
  rw [← eq, mem_part]
  refine ⟨mem_univ _, mem_univ _, fun f hf => (mem_part.mp hu).2.2 f ?_⟩
  exact fun e he => hf e (inter_subset_inter_right h he)

theorem Covers.mono (hw : Covers g X w) (h : X ⊆ D) : Covers g D w := by
  refine ⟨hw.1, fun A ha => ?_⟩
  obtain ⟨v,hv⟩ := (clusters g D univ).nonempty_of_mem_parts ha
  refine (hw.2 _ ((clusters g X univ).part_mem.mpr (mem_univ v))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (part_sub ha h hv) fun i _ _ => hw.1 i

private theorem part_charge (hw : Covers g X w) (h : D ⊆ X) {A R : Finset V}
    (ha : A ∈ (clusters g X univ).parts) (hr : ¬ R ⊆ A) :
    1 ≤ ∑ B ∈ (clusters g D univ).parts.erase R,
      if B ⊆ A then min 1 (∑ v ∈ B, w v) else 0 := by
  let P := clusters g D univ
  let C := (P.parts.erase R).filter fun B => B ⊆ A
  have hs : C ⊆ P.parts := fun _ hB => (mem_erase.mp (mem_filter.mp hB).1).2
  rw [← sum_filter]
  by_cases h1 : ∃ B ∈ C, 1 ≤ ∑ v ∈ B, w v
  · obtain ⟨B,hB,h1⟩ := h1
    refine (le_min le_rfl h1).trans (single_le_sum
      (f := fun U => min 1 (∑ v ∈ U, w v)) ?_ hB)
    exact fun U _ => le_min zero_le_one (sum_nonneg fun v _ => hw.1 v)
  have hu : A ⊆ C.biUnion id := by
    intro v hv
    have hp := part_sub ha h hv
    have hn : P.part v ≠ R := fun e => hr (e ▸ hp)
    exact mem_biUnion.mpr ⟨P.part v,mem_filter.mpr
      ⟨mem_erase.mpr ⟨hn,P.part_mem.mpr (mem_univ _)⟩,hp⟩,P.mem_part_self.mpr (mem_univ _)⟩
  have hd : (↑C : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hb _ hc hne => P.disjoint (hs hb) (hs hc) hne
  refine (hw.2 A ha).trans ((sum_le_sum_of_subset_of_nonneg hu
    (fun v _ _ => hw.1 v)).trans ?_)
  rw [sum_biUnion hd]
  exact sum_le_sum fun B hB => le_min (le_of_not_ge fun hn => h1 ⟨B,hB,hn⟩) le_rfl

theorem Covers.excess_le (hw : Covers g X w) (D : Finset E)
    {R : Finset V} (hr : R ∈ (clusters g D univ).parts) :
    ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1 ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, min 1 (∑ v ∈ B, w v) := by
  let Q := clusters g (X ∪ D) univ
  let P := clusters g D univ
  obtain ⟨v,hv⟩ := P.nonempty_of_mem_parts hr
  let T := Q.part v
  have ht : T ∈ Q.parts := Q.part_mem.mpr (mem_univ _)
  have hc : (Q.parts.card : ℝ) - 1 = ∑ _ ∈ Q.parts.erase T, (1 : ℝ) := by
    have hi := card_pos.mpr (show Q.parts.Nonempty from ⟨T,ht⟩)
    simp [card_erase_of_mem ht,Nat.cast_sub (show 1 ≤ Q.parts.card from hi)]
  rw [hc]
  have h1 : ∀ A ∈ Q.parts.erase T, ¬ R ⊆ A :=
    fun A hA hs => (mem_erase.mp hA).1 (Q.part_eq_of_mem (mem_erase.mp hA).2 (hs hv)).symm
  refine (sum_le_sum fun A hA =>
    part_charge (hw.mono (D := X ∪ D) subset_union_left) subset_union_right
      (mem_erase.mp hA).2 (h1 A hA)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨u,hu⟩ := P.nonempty_of_mem_parts (mem_erase.mp hB).2
  have hn : 0 ≤ min 1 (∑ v ∈ B, w v) := le_min zero_le_one (sum_nonneg fun i _ => hw.1 i)
  calc
    _ ≤ ∑ A ∈ Q.parts, if Q.part u = A then min 1 (∑ v ∈ B, w v) else 0 := by
      refine (sum_le_sum_of_subset_of_nonneg (erase_subset T Q.parts)
        (fun A _ _ => ite_nonneg hn le_rfl)).trans ?_
      refine sum_le_sum fun A hA => ?_
      by_cases hs : B ⊆ A
      · rw [if_pos hs, if_pos (Q.part_eq_of_mem hA (hs hu))]
      · rw [if_neg hs]
        exact ite_nonneg hn le_rfl
    _ = _ := sum_ite_eq_of_mem _ _ (fun _ => _) (Q.part_mem.mpr (mem_univ _))

#print axioms Covers.excess_le

end
end RailBridge.CycleMixture
