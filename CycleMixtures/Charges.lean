import StarFrequency

/-!
# Component charges after free edges

Give each component of a row at least one unit of mass.
Each part of the free edges can pay for at most one component.
If a part forces more weight in that component, reduce its charge by up to one half.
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

private theorem part_charge {q : Finset V → ℝ} (h : D ⊆ X) {A R : Finset V}
    (ha : A ∈ (clusters g X univ).parts) (hr : ¬ R ⊆ A)
    (hpay : ∀ C : Finset (Finset V), (∀ B ∈ C, B ⊆ A) → A ⊆ C.biUnion id →
      (↑C : Set (Finset V)).PairwiseDisjoint id → 1 ≤ ∑ B ∈ C, q B) :
    1 ≤ ∑ B ∈ (clusters g D univ).parts.erase R, if B ⊆ A then q B else 0 := by
  let P := clusters g D univ
  let C := (P.parts.erase R).filter fun B => B ⊆ A
  have hs : C ⊆ P.parts := fun _ hB => (mem_erase.mp (mem_filter.mp hB).1).2
  rw [← sum_filter]
  have hu : A ⊆ C.biUnion id := by
    intro v hv
    have hp := part_sub ha h hv
    have hn : P.part v ≠ R := fun e => hr (e ▸ hp)
    exact mem_biUnion.mpr ⟨P.part v,mem_filter.mpr
      ⟨mem_erase.mpr ⟨hn,P.part_mem.mpr (mem_univ _)⟩,hp⟩,P.mem_part_self.mpr (mem_univ _)⟩
  have hd : (↑C : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hb _ hc hne => P.disjoint (hs hb) (hs hc) hne
  exact hpay C (fun _ hB => (mem_filter.mp hB).2) hu hd

/-- Each component outside the root must receive one unit from its free parts. -/
private theorem parts_excess_le {R : Finset V} (hr : R ∈ (clusters g D univ).parts)
    {q : Finset V → ℝ} (hq : ∀ B, 0 ≤ q B)
    (hpay : ∀ A ∈ (clusters g (X ∪ D) univ).parts, ∀ C : Finset (Finset V),
      (∀ B ∈ C, B ⊆ A) → A ⊆ C.biUnion id → (↑C : Set (Finset V)).PairwiseDisjoint id →
      1 ≤ ∑ B ∈ C, q B) :
    ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1 ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, q B := by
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
    part_charge subset_union_right (mem_erase.mp hA).2 (h1 A hA)
      (hpay A (mem_erase.mp hA).2)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨u,hu⟩ := P.nonempty_of_mem_parts (mem_erase.mp hB).2
  have hn := hq B
  calc
    _ ≤ ∑ A ∈ Q.parts, if Q.part u = A then q B else 0 := by
      refine (sum_le_sum_of_subset_of_nonneg (erase_subset T Q.parts)
        (fun A _ _ => ite_nonneg hn le_rfl)).trans ?_
      refine sum_le_sum fun A hA => ?_
      by_cases hs : B ⊆ A
      · rw [if_pos hs, if_pos (Q.part_eq_of_mem hA (hs hu))]
      · rw [if_neg hs]
        exact ite_nonneg hn le_rfl
    _ = _ := sum_ite_eq_of_mem _ _ (fun _ => _) (Q.part_mem.mpr (mem_univ _))

/-- A part can reserve the weight it must have outside it in the same component. -/
def Credit (g : E → V × V) (X : Finset E) (w : V → ℝ) (d : Finset V → ℝ) : Prop :=
  ∀ B, d B ≤ 1/2 ∧ ∀ A, B ⊆ A → (∀ e ∈ X, (g e).1 ∈ A ↔ (g e).2 ∈ A) →
    d B ≤ ∑ z ∈ A \ B, w z

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem zero_credit (g : E → V × V) (X : Finset E) (hw : ∀ v, 0 ≤ w v) :
    Credit g X w (fun _ => 0) :=
  fun _ => ⟨by norm_num,fun _ _ _ => sum_nonneg fun i _ => hw i⟩

private theorem clipped_sum {I : Type} [DecidableEq I] (s t : I → ℝ) (C : Finset I)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, t i ≤ 1/2)
    (h : 1 ≤ ∑ i ∈ C, s i) (hgap : ∀ i ∈ C, t i ≤ ∑ j ∈ C.erase i, s j) :
    1 ≤ ∑ i ∈ C, min (s i) (1 - t i) := by
  have h0 (i) : 0 ≤ min (s i) (1 - t i) := le_min (hs i) (by linarith [ht i])
  by_cases h1 : ∀ i ∈ C, s i ≤ 1 - t i
  · exact h.trans_eq (sum_congr rfl fun i hi => (min_eq_left (h1 i hi)).symm)
  push_neg at h1
  obtain ⟨i,hi,h1⟩ := h1
  rw [← add_sum_erase C _ hi, min_eq_right h1.le]
  suffices t i ≤ ∑ j ∈ C.erase i, min (s j) (1 - t j) by linarith
  by_cases h2 : ∀ j ∈ C.erase i, s j ≤ 1 - t j
  · exact (hgap i hi).trans_eq (sum_congr rfl fun j hj => (min_eq_left (h2 j hj)).symm)
  push_neg at h2
  obtain ⟨j,hj,h2⟩ := h2
  refine le_trans ?_ (single_le_sum (f := fun u => min (s u) (1 - t u)) (fun u _ => h0 u) hj)
  dsimp only
  rw [min_eq_right h2.le]
  linarith [ht i,ht j]

theorem Covers.excess_le (hw : Covers g X w) {d : Finset V → ℝ} (hd : Credit g X w d)
    (D : Finset E) {R : Finset V} (hr : R ∈ (clusters g D univ).parts) :
    ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1 ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, min (∑ v ∈ B, w v) (1 - d B) := by
  have h0 (B : Finset V) : 0 ≤ ∑ v ∈ B, w v := sum_nonneg fun i _ => hw.1 i
  refine parts_excess_le hr (fun B => le_min (h0 B) (by linarith [(hd B).1])) ?_
  intro A ha C hs hu hdis
  have hsum : ∑ v ∈ A, w v ≤ ∑ B ∈ C, ∑ v ∈ B, w v := by
    refine (sum_le_sum_of_subset_of_nonneg hu (fun v _ _ => hw.1 v)).trans ?_
    exact (sum_biUnion hdis).le
  have hm := hw.mono (D := X ∪ D) subset_union_left
  refine clipped_sum _ d C h0 (fun i => (hd i).1) ((hm.2 A ha).trans hsum) fun B hb => ?_
  have ha' := (mem_clusters.mp ha).2.2.2
  rw [across_full] at ha'
  refine ((hd B).2 A (hs B hb) (fun e he =>
    by_contra fun hn => disjoint_left.mp ha' (mem_union_left _ he) (mem_border.mpr hn))).trans ?_
  rw [← add_sum_erase C _ hb,← sum_sdiff (hs B hb)] at hsum
  linarith only [hsum]

#print axioms Covers.excess_le

end
end RailBridge.CycleMixture
