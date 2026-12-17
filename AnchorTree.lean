import TreeBalance

namespace TreeBalance.BinTree
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem fold_sibling {F : Finset (Finset V)} {l r t : BinTree V}
    (hs : Disjoint l.leaves r.leaves)
    (he : Disjoint (l.leaves ∪ r.leaves) t.leaves)
    (hu : l.leaves ∪ r.leaves ∪ t.leaves = univ)
    (ht : t.DisjointSubtrees) (hr : r.DisjointSubtrees)
    (hlc : l.leavesᶜ ∈ F) (hrf : r.subtrees ⊆ F) (htf : t.subtrees ⊆ F) :
    let w := node r t
    w.DisjointSubtrees ∧ Disjoint l.leaves w.leaves ∧
      l.leaves ∪ w.leaves = univ ∧ w.subtrees ⊆ F := by
  obtain ⟨hlt,hrt⟩ := disjoint_union_left.mp he
  have h : IsPartition3 l.leaves r.leaves t.leaves := ⟨hs,hlt,hrt,hu⟩
  refine ⟨⟨hrt,hr,ht⟩,disjoint_union_right.mpr ⟨hs,hlt⟩,?_,?_⟩
  · simpa only [leaves,union_assoc] using hu
  · rw [subtrees,h.union_right_eq_compl]
    exact insert_subset hlc (union_subset hrf htf)

private theorem peel {F : Finset (Finset V)} {a : V} (t s : BinTree V) (ha : a ∈ t.leaves)
    (ht : t.DisjointSubtrees) (hs : s.DisjointSubtrees) (hd : Disjoint t.leaves s.leaves)
    (hu : t.leaves ∪ s.leaves = univ)
    (hF : ∀ C ∈ t.subtrees, C ∈ F ∧ Cᶜ ∈ F) (hS : s.subtrees ⊆ F) :
    ∃ w : BinTree V, w.DisjointSubtrees ∧ w.leaves = univ.erase a ∧ w.subtrees ⊆ F := by
  induction t generalizing s with
  | leaf u =>
    rw [leaves,mem_singleton] at ha
    subst u
    refine ⟨s,hs,?_,hS⟩
    rw [leaves,disjoint_singleton_left] at hd
    rw [leaves] at hu
    ext v
    have hone : v = a ∨ v ∈ s.leaves := by
      simpa only [mem_union,mem_singleton] using
        (show v ∈ ({a} : Finset V) ∪ s.leaves by rw [hu]; exact mem_univ _)
    simp only [mem_erase,mem_univ,and_true]
    exact ⟨fun h e => hd (e ▸ h),fun h => hone.resolve_left h⟩
  | node l r il ir =>
    rw [leaves] at ha hd hu
    obtain ⟨hlr,hl,hr⟩ := ht
    have hL : ∀ C ∈ l.subtrees, C ∈ F ∧ Cᶜ ∈ F := fun C h =>
      hF C (by rw [subtrees]; exact mem_insert_of_mem (mem_union_left _ h))
    have hR : ∀ C ∈ r.subtrees, C ∈ F ∧ Cᶜ ∈ F := fun C h =>
      hF C (by rw [subtrees]; exact mem_insert_of_mem (mem_union_right _ h))
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨hw,hd',hu',hF'⟩ := fold_sibling hlr hd hu hs hr
        (hL _ l.leaves_mem_subtrees).2 (fun _ h => (hR _ h).1) hS
      exact il _ ha hl hw hd' hu' hL hF'
    · rw [union_comm l.leaves] at hd hu
      obtain ⟨hw,hd',hu',hF'⟩ := fold_sibling hlr.symm hd hu hs hl
        (hR _ r.leaves_mem_subtrees).2 (fun _ h => (hL _ h).1) hS
      exact ir _ ha hr hw hd' hu' hR hF'

/-- A specified anchor can become the first child at the root.
All subtrees of the other child correspond to sides of the initial tree. -/
theorem at_anchor [Nontrivial V] (t : BinTree V) (ht : t.DisjointSubtrees)
    (hu : t.leaves = univ) (a : V) :
    ∃ w : BinTree V, w.DisjointSubtrees ∧ w.leaves = univ.erase a ∧ w.subtrees ⊆ t.sides := by
  have ha : a ∈ t.leaves := by rw [hu]; exact mem_univ _
  have hf (C) (h : C ∈ t.subtrees) : C ∈ t.sides ∧ Cᶜ ∈ t.sides :=
    ⟨mem_union_left _ h,mem_union_right _ (mem_image_of_mem _ h)⟩
  cases t with
  | leaf u =>
    obtain ⟨v,hv⟩ := exists_ne u
    rw [leaves] at hu
    have hx : v ∈ ({u} : Finset V) := by rw [hu]; exact mem_univ _
    exact (hv (mem_singleton.mp hx)).elim
  | node l r =>
    rw [leaves] at ha hu
    obtain ⟨hd,hl,hr⟩ := ht
    rw [subtrees] at hf
    rcases mem_union.mp ha with ha|ha
    · exact peel l r ha hl hr hd hu
        (fun C h => hf C (mem_insert_of_mem (mem_union_left _ h)))
        (fun C h => (hf C (mem_insert_of_mem (mem_union_right _ h))).1)
    · rw [union_comm] at hu
      exact peel r l ha hr hl hd.symm hu
        (fun C h => hf C (mem_insert_of_mem (mem_union_right _ h)))
        (fun C h => (hf C (mem_insert_of_mem (mem_union_left _ h))).1)

#print axioms at_anchor
end TreeBalance.BinTree
