import TightPartition

/-!
# Proper partitions with no admissible merge

Use a partition with a minimum number of parts.
A proper union of two or more parts cannot be a new admissible part.
-/
namespace CutParityLaw

open Finset

noncomputable section


variable {V : Type} [DecidableEq V] {S : Finset V}

theorem proper_partition (T : Finset V → Prop) (hs : ∀ v, T {v}) (hS : 2 ≤ S.card) :
    ∃ P : Finpartition S, 2 ≤ P.parts.card ∧ (∀ A ∈ P.parts, T A ∧ A ⊂ S) ∧
      ∀ Q : Finset (Finset V), Q ⊂ P.parts → 2 ≤ Q.card → ¬ T (Q.biUnion id) := by
  obtain ⟨P,hP,hm,hd,hc⟩ := coarsest_partition T hs S hS
  have h0 : (⊥ : Finset V) ∉ P := fun hp => (hm _ hp).1.ne_empty rfl
  let p : Finpartition S := ⟨P,supIndep_iff_pairwiseDisjoint.mpr hd,
    (sup_eq_biUnion _ _).trans hP,h0⟩
  refine ⟨p,?_,fun A hA => (hm A hA).2,hc⟩
  change 2 ≤ P.card
  by_contra! h
  have hx : P.card = 0 ∨ P.card = 1 := by omega
  rcases hx with he|he
  · rw [card_eq_zero.mp he] at hP
    simp at hP
    rw [← hP] at hS
    simp at hS
  · obtain ⟨A,hA⟩ := card_eq_one.mp he
    have hlt := (hm A (by simp [hA])).2.2
    rw [hA] at hP
    simp at hP
    exact hlt.ne hP

variable (P : Finpartition S)

/-- Part of a vertex of the shore. -/
def cell (v : S) : P.parts := ⟨P.part v,P.part_mem.mpr v.property⟩

theorem cell_mem (v : S) : v.val ∈ (cell P v).val := P.mem_part v.property

theorem part_sub (i : P.parts) : i.val ⊆ S := by
  intro v hv
  rw [← P.biUnion_parts]
  exact mem_biUnion.mpr ⟨i,i.property,hv⟩

theorem cell_eq {v : S} {i : P.parts} : cell P v = i ↔ v.val ∈ i.val := by
  constructor
  · rintro rfl
    exact cell_mem P v
  · exact fun h => Subtype.ext (P.part_eq_of_mem i.property h)

/-- Vertices of the marked parts. -/
def selected (f : P.parts → Bool) : Finset (Finset V) :=
  (univ.filter fun i => f i = true).image Subtype.val

theorem selected_subset (f : P.parts → Bool) : selected P f ⊆ P.parts := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact i.property

@[simp] theorem selected_mem (f : P.parts → Bool) (i : P.parts) :
    i.val ∈ selected P f ↔ f i = true := by
  simp [selected]

theorem selected_card (f : P.parts → Bool) :
    (selected P f).card = (univ.filter fun i => f i = true).card :=
  card_image_of_injective _ Subtype.val_injective

theorem selected_union_sub (f : P.parts → Bool) : (selected P f).biUnion id ⊆ S := by
  intro v hv
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
  exact part_sub P ⟨i,selected_subset P f hi⟩ hv

theorem selected_union_mem (f : P.parts → Bool) (v : S) :
    v.val ∈ (selected P f).biUnion id ↔ f (cell P v) = true := by
  constructor
  · intro hv
    obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
    let i : P.parts := ⟨A,selected_subset P f hA⟩
    rw [(cell_eq P (i := i)).mpr hv]
    exact (selected_mem P f i).mp hA
  · intro h
    exact mem_biUnion.mpr ⟨_,(selected_mem P f _).mpr h,cell_mem P v⟩

#print axioms proper_partition
#print axioms selected_union_mem

end
end CutParityLaw
