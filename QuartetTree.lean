import QuartetNecessity
import BuildRooted

namespace TourDecomposition.Quartet
open Finset TreeBalance

variable {V : Type*} [LinearOrder V] {q : V → V → ℚ} {S : Finset V} {r : V}

private theorem Good.strict (hg : Good q S) (hs : ∀ a b, q a b = q b a)
    (hr : r ∈ S) {A : Finset V} (hsub : A ⊆ S.erase r)
    (hcl : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ S.erase r, a ≠ b → c ∉ A → close q r a b c) :
    StrictOn q S A := by
  intro u v x y hu hv hx hy huA hxA hvA hyA hux hvy
  rw [add_comm (q u x),hs u v,hs x y]
  by_cases hur : u = r
  · subst u
    rw [hs r x]
    exact (hcl v hvA y hyA x (mem_erase.mpr ⟨hux.symm,hx⟩) hvy hxA).2
  have hu' := mem_erase.mpr ⟨hur,hu⟩
  have h₁ := hcl v hvA y hyA u hu' hvy huA
  by_cases hxr : x = r
  · subst x
    exact h₁.1
  have hx' := mem_erase.mpr ⟨hxr,hx⟩
  have h₂ := hcl v hvA y hyA x hx' hvy hxA
  have h₃ := hg r hr v (hsub hvA) y (hsub hyA) u hu' hvy
    (ne_of_mem_of_not_mem hvA huA) (ne_of_mem_of_not_mem hyA huA)
  exact ((h₃.2 x hx' (ne_of_mem_of_not_mem hvA hxA)
    (ne_of_mem_of_not_mem hyA hxA) hux).2.2 h₁ h₂).1

/-- The comparison tree has the clean anchor as its first leaf.
Each subtree satisfies the strict exchange inequality. -/
theorem Good.build (hg : Good q S) (hs : ∀ a b, q a b = q b a)
    (hr : r ∈ S) (hn : 1 < S.card) :
    ∃ w : BinTree V, BuildRooted.build (close q r) (S.erase r) = some w ∧
      let t := BinTree.node (.leaf r) w
      t.DisjointSubtrees ∧ t.leaves = S ∧ ∀ A ∈ t.subtrees, StrictOn q S A := by
  have hne : (S.erase r).Nonempty := card_pos.mp (by rw [card_erase_of_mem hr]; omega)
  obtain ⟨w,he,hw,hl,hcl⟩ := BuildRooted.build_spec hne (hg.laws hr)
  have hun : ({r} : Finset V) ∪ w.leaves = S := by
    rw [hl]
    ext x
    simp only [mem_union,mem_singleton,mem_erase]
    by_cases h : x = r
    · simp [h,hr]
    · simp [h]
  refine ⟨w,he,⟨?_,trivial,hw⟩,hun,?_⟩
  · rw [BinTree.leaves,hl,disjoint_singleton_left]
    exact not_mem_erase _ _
  intro A hA
  simp only [BinTree.subtrees,BinTree.leaves,mem_insert,mem_union,mem_singleton,hun] at hA
  rcases hA with rfl|rfl|hA
  · exact strictOn_of_subset (Subset.refl _)
  · intro u v x y _ _ _ _ _ _ hv hy _ hvy
    exact False.elim (hvy ((mem_singleton.mp hv).trans (mem_singleton.mp hy).symm))
  · apply hg.strict hs hr _ (hcl A hA)
    rw [← hl]
    exact BinTree.subset_leaves_of_mem_subtrees hA

variable [Fintype V]

/-- Select the first clean city as the anchor. Use `z` for a set of size zero or one.
Attach all other cities above the clean tree. -/
def tree (q : V → V → ℚ) (S : Finset V) (z : V) : BinTree V :=
  if h : 1 < S.card then
    let r := S.min' (card_pos.mp (Nat.zero_lt_of_lt h))
    match BuildRooted.build (close q r) (S.erase r) with
    | some w => attachExceptions (.node (.leaf r) w)
    | none => anchoredExceptions z
  else anchoredExceptions z

theorem Good.tree_spec (hg : Good q S) (hs : ∀ a b, q a b = q b a) (z : V) :
    (tree q S z).DisjointSubtrees ∧ (tree q S z).leaves = univ ∧
    ∀ A ∈ (tree q S z).sides, StrictOn q S A := by
  by_cases h : 1 < S.card
  · let r := S.min' (card_pos.mp (Nat.zero_lt_of_lt h))
    have hr : r ∈ S := S.min'_mem _
    obtain ⟨w,he,ht,hl,hstr⟩ := hg.build hs hr h
    dsimp only [r] at he
    simp only [tree,dif_pos h,he]
    exact ⟨attachExceptions_disjoint _ ht,attachExceptions_leaves _,
      attachExceptions_strict_sides hl hs hstr⟩
  · rw [tree,dif_neg h]
    exact ⟨anchoredExceptions_disjoint z,anchoredExceptions_leaves z,
      anchoredExceptions_strict_sides z (le_of_not_gt h)⟩

/-- For symmetric costs, the tests on at most five clean cities characterize strict binary trees. -/
theorem tree_iff (hs : ∀ a b, q a b = q b a) (S : Finset V) (z : V) :
    (∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
      ∀ A ∈ t.sides, StrictOn q S A) ↔ ∀ A ⊆ S, A.card ≤ 5 → Good q A := by
  rw [← good_local]
  exact ⟨fun ⟨_,ht,hu,hstr⟩ => good_of_tree hs ht hu hstr,
    fun h => ⟨_,h.tree_spec hs z⟩⟩

#print axioms Good.build
#print axioms Good.tree_spec
#print axioms tree_iff
end TourDecomposition.Quartet
