import LaminarEven

/-!
# A partition at a terminal branch

The children of a smallest branch and its exterior form one
partition. Each remaining split keeps all children on one side.
-/

namespace HalfCuts
open Finset Domino
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Remove the partition at the end of a laminar family. -/
theorem peel_partition (F : Finset (Finset V)) (r : V)
    (hf : F.Nonempty) (hn : ∀ S ∈ F, S.Nonempty ∧ r ∉ S)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ a b, Even (span F a b)) :
    ∃ (P : Finpartition (univ : Finset V)) (G : Finset (Finset V)) (D : ↥P.parts),
      G ⊂ F ∧ 3 ≤ P.parts.card ∧ P.parts.card + G.card = F.card ∧
      (∀ a b, span F a b = 2 * step (label P) a b + span G a b) ∧
      (∀ a b, label P a ≠ D → label P b ≠ D → span G a b = 0) := by
  obtain ⟨B,hB,C,hC,hd,hcover,hsize⟩ := bottom_cluster F r hf hn hl he
  have sub {A} (ha : A ∈ C) : A ⊆ B := ((hC _).mp ha).2.1
  have ho : Bᶜ ∉ C := fun h => (hn B hB).2 (sub h (mem_compl.mpr (hn B hB).2))
  have hb : B ∉ C := fun h => (Finset.ssubset_iff_subset_ne.mp ((hC _).mp h).2).2 rfl
  let L := insert Bᶜ C
  have hex (x : V) (_ : x ∈ univ) : ∃! A, A ∈ L ∧ x ∈ A := by
    by_cases hx : x ∈ B
    · obtain ⟨A,ha,hax⟩ := hcover x hx
      refine ⟨A,⟨mem_insert_of_mem ha,hax⟩,?_⟩
      rintro D ⟨hD,hxD⟩
      rcases mem_insert.mp hD with rfl|hD
      · exact (mem_compl.mp hxD hx).elim
      exact Classical.byContradiction fun hne => disjoint_left.mp (hd D hD A ha hne) hxD hax
    refine ⟨Bᶜ,⟨mem_insert_self _ _,mem_compl.mpr hx⟩,?_⟩
    rintro D ⟨hD,hxD⟩
    exact (mem_insert.mp hD).resolve_right (fun h => hx (sub h hxD))
  have hne : ∅ ∉ L := by
    intro h
    rcases mem_insert.mp h with h|h
    · have hrr := mem_compl.mpr (hn B hB).2
      rw [← h] at hrr
      simp at hrr
    exact (hn ∅ ((hC _).mp h).1).1.ne_empty rfl
  let P := Finpartition.ofExistsUnique L (fun _ _ => subset_univ _) hex hne
  have hp : P.parts = insert Bᶜ C := rfl
  let D : ↥P.parts := ⟨Bᶜ,by rw [hp]; exact mem_insert_self _ _⟩
  let G := F \ insert B C
  have hsub : insert B C ⊆ F := insert_subset hB (fun A hA => ((hC _).mp hA).1)
  have hg : G ⊂ F := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hB)).2 (mem_insert_self _ _)⟩
  refine ⟨P,G,D,hg,?_,?_,?_,?_⟩
  · rw [hp,card_insert_of_not_mem ho]
    omega
  · rw [hp,card_insert_of_not_mem ho,add_comm,← card_insert_of_not_mem hb]
    exact card_sdiff_add_card_eq_card hsub
  · intro a b
    rw [← span_parts,hp]
    have hpart : span (insert Bᶜ C) a b = span (insert B C) a b := by
      rw [span,span,sum_insert ho,sum_insert hb,across_compl]
    rw [hpart,add_comm]
    exact (sum_sdiff (f := fun A => across A a b) hsub).symm
  · intro a b ha hb'
    have hinside (z : V) (hz : label P z ≠ D) : z ∈ B := by
      exact Classical.byContradiction fun hab =>
        hz (Subtype.ext (P.part_eq_of_mem (a := z) D.property (mem_compl.mpr hab)))
    have haB := hinside a ha
    have hbB := hinside b hb'
    refine sum_eq_zero fun S hS => ?_
    obtain ⟨hS,hout⟩ := mem_sdiff.mp hS
    rcases hl S hS B hB with h|h|h
    · have haS : a ∉ S := fun hh => disjoint_left.mp h hh haB
      have hbS : b ∉ S := fun hh => disjoint_left.mp h hh hbB
      simp [across,haS,hbS]
    · have hne' : S ≠ B := fun heq => hout (mem_insert.mpr (Or.inl heq))
      exact (hout (mem_insert_of_mem ((hC _).mpr
        ⟨hS,Finset.ssubset_iff_subset_ne.mpr ⟨h,hne'⟩⟩))).elim
    · simp [across,h haB,h hbB]

#print axioms peel_partition
end
end HalfCuts
