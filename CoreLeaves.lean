import CycleBall

/-!
# Leaf removal above a core

Each vertex in `U` has two or more neighbors in `U`.
Let `T` contain `U` and have eight or fewer vertices.
Remove a vertex of degree zero or one in `T` if possible.
Each step decreases the number of vertices of degree three or more by a maximum of one.
-/

namespace CyclePorts

open Finset

/-- The core bound holds for each superset `T` of `U` that has eight or fewer vertices. -/
theorem core_leaves {V : Type} [DecidableEq V]
    (N : V → Finset V)
    (hs : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hcore : ∀ S : Finset V, S.Nonempty → S.card ≤ 8 →
      (∀ x ∈ S, 2 ≤ (S ∩ N x).card) →
      6 + (S.filter fun x => 3 ≤ (S ∩ N x).card).card ≤ S.card)
    (U : Finset V) (hne : U.Nonempty) (hu : ∀ x ∈ U, 2 ≤ (U ∩ N x).card)
    (T : Finset V) (hut : U ⊆ T) (ht : T.card ≤ 8) :
    6 + (T.filter fun x => 3 ≤ (T ∩ N x).card).card ≤ T.card := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hmin : ∀ x ∈ T, 2 ≤ (T ∩ N x).card
    · exact hcore T (hne.mono hut) ht hmin
    · have hex : ∃ x ∈ T, (T ∩ N x).card ≤ 1 := by
        by_contra h
        apply hmin
        intro x hx
        by_contra hlt
        exact h ⟨x, hx, by omega⟩
      obtain ⟨x, hxT, hxdeg⟩ := hex
      have hxU : x ∉ U := by
        intro hxU
        have h1 : 2 ≤ (U ∩ N x).card := hu x hxU
        have h2 : (U ∩ N x).card ≤ (T ∩ N x).card :=
          card_le_card (inter_subset_inter_right hut)
        omega
      let T' : Finset V := T.erase x
      have hss : T' ⊂ T := erase_ssubset hxT
      have hcard : T'.card + 1 = T.card := card_erase_add_one hxT
      have hut' : U ⊆ T' := fun u huU =>
        mem_erase.mpr ⟨fun h => hxU (h ▸ huU), hut huU⟩
      have hih : 6 + (T'.filter fun y => 3 ≤ (T' ∩ N y).card).card ≤ T'.card :=
        ih T' hss hut' (by omega)
      have hsub :
          (T.filter fun y => 3 ≤ (T ∩ N y).card) ⊆
            (T'.filter fun y => 3 ≤ (T' ∩ N y).card) ∪ (T ∩ N x) := by
        intro y hy
        obtain ⟨hyT, hydeg⟩ := mem_filter.mp hy
        by_cases hyn : y ∈ N x
        · exact mem_union_right _ (mem_inter.mpr ⟨hyT, hyn⟩)
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hyT⟩, ?_⟩)
          · rintro rfl
            omega
          · have hny : T ∩ N y ⊆ T' ∩ N y := by
              intro z hz
              obtain ⟨hzT, hzy⟩ := mem_inter.mp hz
              refine mem_inter.mpr ⟨mem_erase.mpr ⟨?_, hzT⟩, hzy⟩
              intro hzx
              exact hyn ((hs x y).mpr (hzx ▸ hzy))
            exact hydeg.trans (card_le_card hny)
      have hbound :
          (T.filter fun y => 3 ≤ (T ∩ N y).card).card ≤
            (T'.filter fun y => 3 ≤ (T' ∩ N y).card).card + (T ∩ N x).card :=
        (card_le_card hsub).trans (card_union_le _ _)
      omega

#print axioms core_leaves

end CyclePorts
