import TreeBalance
import RootedClusters

namespace TreeClusters

open TreeBalance
open RootedClusters

private theorem nonempty_of_mem_subtrees {V : Type*} [DecidableEq V]
    {t : BinTree V} {A : Finset V} (hA : A ∈ t.subtrees) : A.Nonempty := by
  induction t with
  | leaf v =>
    simp only [BinTree.subtrees, Finset.mem_singleton] at hA
    rw [hA]
    exact Finset.singleton_nonempty v
  | node l r ihl ihr =>
    simp only [BinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hA
    rcases hA with rfl | hl | hr
    · exact l.leaves_nonempty.mono Finset.subset_union_left
    · exact ihl hl
    · exact ihr hr

private theorem close_mono {V : Type*} {F G : Finset (Finset V)} (hFG : F ⊆ G)
    {a b c : V} (h : close F a b c) : close G a b c := by
  rcases h with ⟨A, hA, ha, hb, hc⟩
  exact ⟨A, hFG hA, ha, hb, hc⟩

/-- For three different leaves of a disjoint binary tree, one pair satisfies `close`. -/
theorem close_triple {V : Type*} [DecidableEq V] {t : BinTree V} (ht : t.DisjointSubtrees)
    {a b c : V} (ha : a ∈ t.leaves) (hb : b ∈ t.leaves) (hc : c ∈ t.leaves)
    (hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    close t.subtrees a b c ∨ close t.subtrees a c b ∨ close t.subtrees b c a := by
  induction t with
  | leaf v =>
    simp only [BinTree.leaves, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | node l r ihl ihr =>
    rcases ht with ⟨hdisj, hl, hr⟩
    have hsubL : l.subtrees ⊆ (BinTree.node l r).subtrees := fun s hs => by
      simp [BinTree.subtrees, hs]
    have hsubR : r.subtrees ⊆ (BinTree.node l r).subtrees := fun s hs => by
      simp [BinTree.subtrees, hs]
    have hl_mem : l.leaves ∈ (BinTree.node l r).subtrees := hsubL l.leaves_mem_subtrees
    have hr_mem : r.leaves ∈ (BinTree.node l r).subtrees := hsubR r.leaves_mem_subtrees
    simp only [BinTree.leaves, Finset.mem_union] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · rcases ihl hl ha hb hc with h | h | h
      · exact Or.inl (close_mono hsubL h)
      · exact Or.inr (Or.inl (close_mono hsubL h))
      · exact Or.inr (Or.inr (close_mono hsubL h))
    · exact Or.inl ⟨l.leaves, hl_mem, ha, hb, Finset.disjoint_right.mp hdisj hc⟩
    · exact Or.inr (Or.inl ⟨l.leaves, hl_mem, ha, hc, Finset.disjoint_right.mp hdisj hb⟩)
    · exact Or.inr (Or.inr ⟨r.leaves, hr_mem, hb, hc, Finset.disjoint_left.mp hdisj ha⟩)
    · exact Or.inr (Or.inr ⟨l.leaves, hl_mem, hb, hc, Finset.disjoint_right.mp hdisj ha⟩)
    · exact Or.inr (Or.inl ⟨r.leaves, hr_mem, ha, hc, Finset.disjoint_left.mp hdisj hb⟩)
    · exact Or.inl ⟨r.leaves, hr_mem, ha, hb, Finset.disjoint_left.mp hdisj hc⟩
    · rcases ihr hr ha hb hc with h | h | h
      · exact Or.inl (close_mono hsubR h)
      · exact Or.inr (Or.inl (close_mono hsubR h))
      · exact Or.inr (Or.inr (close_mono hsubR h))

/-- If two disjoint binary trees have the same leaves and the same `close`, they have the same `subtrees`. -/
theorem subtrees_eq_of_close_eq {V : Type*} [DecidableEq V] {t u : BinTree V}
    (ht : t.DisjointSubtrees) (hu : u.DisjointSubtrees)
    (hleaves : t.leaves = u.leaves)
    (hclose : ∀ a ∈ t.leaves, ∀ b ∈ t.leaves, ∀ c ∈ t.leaves,
      a ≠ b → a ≠ c → b ≠ c → (close t.subtrees a b c ↔ close u.subtrees a b c)) :
    t.subtrees = u.subtrees := by
  refine RootedClusters.eq_of_close_eq
    (BinTree.subtrees_laminar ht)
    (BinTree.subtrees_laminar hu)
    (fun A hA => ⟨nonempty_of_mem_subtrees hA, BinTree.subset_leaves_of_mem_subtrees hA⟩)
    (fun B hB => ⟨nonempty_of_mem_subtrees hB, by rw [hleaves]; exact BinTree.subset_leaves_of_mem_subtrees hB⟩)
    (fun x hx => BinTree.singleton_mem_subtrees hx)
    (fun x hx => BinTree.singleton_mem_subtrees (hleaves ▸ hx))
    t.leaves_mem_subtrees
    (by rw [hleaves]; exact u.leaves_mem_subtrees)
    hclose

/-- A cluster family displays the unrooted quartet split of `a, b` and `c, d`. -/
def displaysQuartet {V : Type*} (F : Finset (Finset V)) (a b c d : V) : Prop :=
  (∃ A ∈ F, a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A) ∨
  (∃ A ∈ F, c ∈ A ∧ d ∈ A ∧ a ∉ A ∧ b ∉ A)

private theorem quartet_of_close {V : Type*} [DecidableEq V] {t : BinTree V}
    (ht : t.DisjointSubtrees) {x y z w : V}
    (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) (hz : z ∈ t.leaves) (hw : w ∈ t.leaves)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w)
    (hxyz : close t.subtrees x y z) :
    (∃ A ∈ t.subtrees, x ∈ A ∧ y ∈ A ∧ z ∉ A ∧ w ∉ A) ∨
    (∃ A ∈ t.subtrees, x ∈ A ∧ w ∈ A ∧ y ∉ A ∧ z ∉ A) ∨
    (∃ A ∈ t.subtrees, y ∈ A ∧ w ∈ A ∧ x ∉ A ∧ z ∉ A) := by
  have hF : Laminar t.subtrees := BinTree.subtrees_laminar ht
  rcases close_triple ht hx hz hw hxz hxw hzw with hxzw | hxwz | hzwx
  · have hxyw : close t.subtrees x y w := (close_trans hF hxyz hxzw).1
    exact Or.inl (close_single_set hF hxyz hxyw)
  · rcases close_triple ht hx hy hw hxy hxw hyw with hxyw | hxwy | hywx
    · exact Or.inl (close_single_set hF hxyz hxyw)
    · exact Or.inr (Or.inl (close_single_set hF hxwy hxwz))
    · have hywz : close t.subtrees y w z := close_join hF hxyz hxwz
      exact Or.inr (Or.inr (close_single_set hF hywx hywz))
  · rcases hxyz with ⟨A, hA, hxA, hyA, hzA⟩
    rcases hzwx with ⟨B, hB, hzB, hwB, hxB⟩
    rcases hF A hA B hB with hAB | hBA | hdisj
    · exact absurd (hAB hxA) hxB
    · exact absurd (hBA hzB) hzA
    · exact Or.inl ⟨A, hA, hxA, hyA, hzA, Finset.disjoint_right.mp hdisj hwB⟩

/-- On four different leaves of a disjoint binary tree, `subtrees` displays one unrooted quartet split. -/
theorem quartet_displayed {V : Type*} [DecidableEq V] {t : BinTree V} (ht : t.DisjointSubtrees)
    {a b c d : V}
    (ha : a ∈ t.leaves) (hb : b ∈ t.leaves) (hc : c ∈ t.leaves) (hd : d ∈ t.leaves)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    displaysQuartet t.subtrees a b c d ∨
    displaysQuartet t.subtrees a c b d ∨
    displaysQuartet t.subtrees a d b c := by
  rcases close_triple ht ha hb hc hab hac hbc with habc | hacb | hbca
  · rcases quartet_of_close ht ha hb hc hd hab hac had hbd hcd habc with
      ⟨A, hA, haA, hbA, hcA, hdA⟩ | ⟨A, hA, haA, hdA, hbA, hcA⟩ | ⟨A, hA, hbA, hdA, haA, hcA⟩
    · exact Or.inl (Or.inl ⟨A, hA, haA, hbA, hcA, hdA⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨A, hA, haA, hdA, hbA, hcA⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨A, hA, hbA, hdA, haA, hcA⟩))
  · rcases quartet_of_close ht ha hc hb hd hac hab had hcd hbd hacb with
      ⟨A, hA, haA, hcA, hbA, hdA⟩ | ⟨A, hA, haA, hdA, hcA, hbA⟩ | ⟨A, hA, hcA, hdA, haA, hbA⟩
    · exact Or.inr (Or.inl (Or.inl ⟨A, hA, haA, hcA, hbA, hdA⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨A, hA, haA, hdA, hbA, hcA⟩))
    · exact Or.inl (Or.inr ⟨A, hA, hcA, hdA, haA, hbA⟩)
  · rcases quartet_of_close ht hb hc ha hd hbc hab.symm hbd hcd had hbca with
      ⟨A, hA, hbA, hcA, haA, hdA⟩ | ⟨A, hA, hbA, hdA, hcA, haA⟩ | ⟨A, hA, hcA, hdA, hbA, haA⟩
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hbA, hcA, haA, hdA⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨A, hA, hbA, hdA, haA, hcA⟩))
    · exact Or.inl (Or.inr ⟨A, hA, hcA, hdA, haA, hbA⟩)

#print axioms close_triple
#print axioms subtrees_eq_of_close_eq
#print axioms quartet_displayed

end TreeClusters
