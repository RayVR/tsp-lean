import GlobalPorts

namespace TourDecomposition
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The strict exchange inequality on the clean cities at one cut. -/
def StrictOn (q : V → V → ℚ) (S A : Finset V) : Prop :=
  ∀ u v x y,
    u ∈ S → v ∈ S → x ∈ S → y ∈ S →
    u ∉ A → x ∉ A → v ∈ A → y ∈ A →
    u ≠ x → v ≠ y → q u x + q v y < q u v + q x y

/-- Add each listed leaf above the current root. -/
def attachList : List V → BinTree V → BinTree V
  | [], t => t
  | v :: vs, t => attachList vs (.node t (.leaf v))

/-- Add all specified leaves in the linear order. -/
def attachSet (D : Finset V) (t : BinTree V) : BinTree V :=
  attachList (D.sort (· ≤ ·)) t

/-- Add each missing leaf to the clean tree. -/
def attachExceptions (t : BinTree V) : BinTree V :=
  attachSet t.leavesᶜ t

/-- Use one anchor when the clean set has no available tree. -/
def anchoredExceptions (r : V) : BinTree V :=
  attachSet ({r}ᶜ : Finset V) (.leaf r)

omit [Fintype V] in
theorem attachList_leaves (xs : List V) (t : BinTree V) :
    (attachList xs t).leaves = t.leaves ∪ xs.toFinset := by
  induction xs generalizing t with
  | nil => simp [attachList]
  | cons x xs ih =>
      rw [attachList,ih]
      simp only [BinTree.leaves,List.toFinset_cons]
      ext v
      simp
      tauto

omit [Fintype V] in
theorem attachList_disjoint (xs : List V) (t : BinTree V)
    (ht : t.DisjointSubtrees) (hxs : xs.Nodup)
    (hd : Disjoint t.leaves xs.toFinset) : (attachList xs t).DisjointSubtrees := by
  induction xs generalizing t with
  | nil => simpa [attachList]
  | cons x xs ih =>
      simp only [List.nodup_cons,List.toFinset_cons] at hxs hd
      apply ih (.node t (.leaf x))
      · simp only [BinTree.DisjointSubtrees,BinTree.leaves]
        refine ⟨?_,ht,trivial⟩
        rw [Finset.disjoint_singleton_right]
        intro hx
        exact Finset.disjoint_left.mp hd hx (Finset.mem_insert_self x _)
      · exact hxs.2
      · change Disjoint (t.leaves ∪ {x}) xs.toFinset
        rw [Finset.disjoint_left]
        intro y hy hyxs
        rcases Finset.mem_union.mp hy with hyt | hyx
        · exact Finset.disjoint_left.mp hd hyt (Finset.mem_insert_of_mem hyxs)
        · have hyx' : y = x := Finset.mem_singleton.mp hyx
          subst y
          exact hxs.1 (by simpa using hyxs)

omit [Fintype V] [LinearOrder V] in
theorem strictOn_of_subset {q : V → V → ℚ} {S A : Finset V} (hSA : S ⊆ A) :
    StrictOn q S A := by
  intro u v x y hu _ _ _ hout _ _ _ _ _
  exact False.elim (hout (hSA hu))

omit [Fintype V] [LinearOrder V] in
theorem strictOn_of_disjoint {q : V → V → ℚ} {S A : Finset V} (hSA : Disjoint S A) :
    StrictOn q S A := by
  intro u v x y _ hv _ _ _ _ hvin _ _ _
  exact False.elim (Finset.disjoint_left.mp hSA hv hvin)

theorem strictOn_compl {q : V → V → ℚ} {S A : Finset V}
    (hs : ∀ u v, q u v = q v u) (h : StrictOn q S A) : StrictOn q S Aᶜ := by
  intro u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  have huIn : u ∈ A := by simpa using huA
  have hxIn : x ∈ A := by simpa using hxA
  have hvOut : v ∉ A := by simpa using hvA
  have hyOut : y ∉ A := by simpa using hyA
  have h' := h v u y x hv hu hy hx hvOut hyOut huIn hxIn hvy hux
  simpa only [add_comm,hs v u,hs y x] using h'

omit [Fintype V] in
theorem attachList_strict_subtrees {q : V → V → ℚ} {S : Finset V}
    (xs : List V) (t : BinTree V)
    (hsub : ∀ A ∈ t.subtrees, StrictOn q S A)
    (hclean : S ⊆ t.leaves) (hout : ∀ x ∈ xs, x ∉ S) :
    ∀ A ∈ (attachList xs t).subtrees, StrictOn q S A := by
  induction xs generalizing t with
  | nil => simpa [attachList]
  | cons x xs ih =>
      apply ih (.node t (.leaf x))
      · intro A hA
        simp only [BinTree.subtrees,Finset.mem_insert,Finset.mem_union] at hA
        rcases hA with rfl | hA | hA
        · apply strictOn_of_subset
          exact hclean.trans Finset.subset_union_left
        · exact hsub A hA
        · simp only [BinTree.subtrees,Finset.mem_singleton] at hA
          rw [hA]
          apply strictOn_of_disjoint
          exact Finset.disjoint_singleton_right.mpr (hout x (by simp))
      · exact hclean.trans Finset.subset_union_left
      · intro y hy
        exact hout y (by simp [hy])

omit [Fintype V] in
theorem attachSet_leaves (D : Finset V) (t : BinTree V) :
    (attachSet D t).leaves = t.leaves ∪ D := by
  rw [attachSet,attachList_leaves]
  simp

omit [Fintype V] in
theorem attachSet_disjoint (D : Finset V) (t : BinTree V)
    (ht : t.DisjointSubtrees) (hd : Disjoint t.leaves D) :
    (attachSet D t).DisjointSubtrees := by
  apply attachList_disjoint
  · exact ht
  · exact Finset.sort_nodup (· ≤ ·) D
  · simpa only [Finset.sort_toFinset] using hd

omit [Fintype V] in
theorem attachSet_strict_subtrees {q : V → V → ℚ} {S D : Finset V}
    (t : BinTree V) (hsub : ∀ A ∈ t.subtrees, StrictOn q S A)
    (hclean : S ⊆ t.leaves) (hd : Disjoint S D) :
    ∀ A ∈ (attachSet D t).subtrees, StrictOn q S A := by
  apply attachList_strict_subtrees
  · exact hsub
  · exact hclean
  · intro x hx hS
    exact Finset.disjoint_left.mp hd hS (by simpa using hx)

theorem attachExceptions_leaves (t : BinTree V) :
    (attachExceptions t).leaves = univ := by
  rw [attachExceptions,attachSet_leaves]
  exact Finset.union_compl _

theorem attachExceptions_disjoint (t : BinTree V) (ht : t.DisjointSubtrees) :
    (attachExceptions t).DisjointSubtrees := by
  apply attachSet_disjoint
  · exact ht
  · rw [Finset.disjoint_left]
    exact fun _ hx hx' => (Finset.mem_compl.mp hx') hx

theorem attachExceptions_strict_subtrees {q : V → V → ℚ} {S : Finset V}
    {t : BinTree V} (hleaves : t.leaves = S)
    (hsub : ∀ A ∈ t.subtrees, StrictOn q S A) :
    ∀ A ∈ (attachExceptions t).subtrees, StrictOn q S A := by
  apply attachSet_strict_subtrees t hsub
  · rw [hleaves]
  · rw [hleaves]
    rw [Finset.disjoint_left]
    exact fun _ hx hx' => (Finset.mem_compl.mp hx') hx

theorem attachExceptions_strict_sides {q : V → V → ℚ} {S : Finset V}
    {t : BinTree V} (hleaves : t.leaves = S)
    (hsymm : ∀ u v, q u v = q v u)
    (hsub : ∀ A ∈ t.subtrees, StrictOn q S A) :
    ∀ A ∈ (attachExceptions t).sides, StrictOn q S A := by
  intro A hA
  rcases Finset.mem_union.mp hA with hA | hA
  · exact attachExceptions_strict_subtrees hleaves hsub A hA
  · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    exact strictOn_compl hsymm (attachExceptions_strict_subtrees hleaves hsub B hB)

theorem anchoredExceptions_leaves (r : V) : (anchoredExceptions r).leaves = univ := by
  rw [anchoredExceptions,attachSet_leaves]
  exact Finset.union_compl {r}

theorem anchoredExceptions_disjoint (r : V) : (anchoredExceptions r).DisjointSubtrees := by
  apply attachSet_disjoint
  · trivial
  · rw [Finset.disjoint_left]
    exact fun _ hx hx' => (Finset.mem_compl.mp hx') hx

theorem anchoredExceptions_strict_sides {q : V → V → ℚ} (r : V)
    {S : Finset V} (hcard : S.card ≤ 1) :
    ∀ A ∈ (anchoredExceptions r).sides, StrictOn q S A := by
  intro A hA u v x y hu hv hx hy _ _ _ _ hux _
  have huv : u = v := by
    exact Finset.card_le_one.mp hcard u hu v hv
  have hxy : x = v := by
    exact Finset.card_le_one.mp hcard x hx v hv
  exact False.elim (hux (huv.trans hxy.symm))

/-- Strict clean inequalities imply the weak inequalities for a global dirty set. -/
theorem strictSides_to_globalWeak {q : V → V → ℚ} {S D : Finset V}
    {T : BinTree V} (hSD : S = Dᶜ)
    (hstrict : ∀ C ∈ T.sides, StrictOn q S C) :
    ∀ C ∈ T.sides, ∀ u v x y,
      u ∉ C → x ∉ C → v ∈ C → y ∈ C →
      u ∉ D → v ∉ D → x ∉ D → y ∉ D →
      u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y := by
  intro C hC u v x y huC hxC hvC hyC huD hvD hxD hyD hux hvy
  apply le_of_lt
  apply hstrict C hC u v x y
  · simpa [hSD] using huD
  · simpa [hSD] using hvD
  · simpa [hSD] using hxD
  · simpa [hSD] using hyD
  · exact huC
  · exact hxC
  · exact hvC
  · exact hyC
  · exact hux
  · exact hvy

#print axioms attachExceptions_leaves
#print axioms attachExceptions_disjoint
#print axioms attachExceptions_strict_sides
#print axioms anchoredExceptions_leaves
#print axioms anchoredExceptions_disjoint
#print axioms anchoredExceptions_strict_sides
#print axioms strictSides_to_globalWeak

end TourDecomposition
