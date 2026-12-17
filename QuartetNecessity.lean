import QuartetData
import TreeClusters
import AnchorTree

namespace TourDecomposition.Quartet
open Finset TreeBalance

variable {V : Type*} [DecidableEq V] {q : V → V → ℚ} {S : Finset V}
  {r : V} {t u : BinTree V}

/-- On clean triples the cost comparison recovers the exact cluster relation.
The tree can contain dirty leaves. -/
theorem close_iff (hs : ∀ a b, q a b = q b a) (hr : r ∈ S)
    (ht : t.DisjointSubtrees) (hin : S.erase r ⊆ t.leaves) (hout : r ∉ t.leaves)
    (hstrict : ∀ A ∈ t.subtrees, StrictOn q S A)
    {a b c : V} (ha : a ∈ S.erase r) (hb : b ∈ S.erase r) (hc : c ∈ S.erase r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    close q r a b c ↔ RootedClusters.close t.subtrees a b c := by
  have hwin : ∀ {x y z : V}, x ∈ S.erase r → y ∈ S.erase r → z ∈ S.erase r →
      x ≠ y → RootedClusters.close t.subtrees x y z → close q r x y z := by
    rintro x y z hx hy hz hxy ⟨A,hA,hxA,hyA,hzA⟩
    have hrA : r ∉ A := fun h => hout (BinTree.subset_leaves_of_mem_subtrees hA h)
    exact wins_of_strict hs (hstrict A hA) (mem_of_mem_erase hx) (mem_of_mem_erase hy)
      (mem_of_mem_erase hz) hr hxA hyA hzA hrA hxy (mem_erase.mp hz).1
  refine ⟨fun h => ?_,hwin ha hb hc hab⟩
  rcases TreeClusters.close_triple ht (hin ha) (hin hb) (hin hc) hab hac hbc with h'|h'|h'
  · exact h'
  · exact False.elim (not_lt_of_ge h.1.le (hwin ha hc hb hac h').1)
  · have hg := (hwin hb hc ha hbc h').1
    rw [hs b a,add_comm (q b c)] at hg
    exact False.elim (not_lt_of_ge h.2.le hg)

/-- Two clean rooted trees with the same anchor have the same clusters. -/
theorem clusters_unique (hs : ∀ a b, q a b = q b a) (hr : r ∈ S)
    (ht : t.DisjointSubtrees) (hu : u.DisjointSubtrees)
    (hlt : t.leaves = S.erase r) (hlu : u.leaves = S.erase r)
    (hst : ∀ A ∈ t.subtrees, StrictOn q S A) (hsu : ∀ A ∈ u.subtrees, StrictOn q S A) :
    t.subtrees = u.subtrees := by
  apply TreeClusters.subtrees_eq_of_close_eq ht hu (hlt.trans hlu.symm)
  rw [hlt]
  intro a ha b hb c hc hab hac hbc
  have h₁ := close_iff hs hr ht hlt.ge (by simp [hlt]) hst ha hb hc hab hac hbc
  have h₂ := close_iff hs hr hu hlu.ge (by simp [hlu]) hsu ha hb hc hab hac hbc
  exact h₁.symm.trans h₂

/-- All strict binary trees satisfy the local tests on the clean set. -/
theorem good_of_tree [Fintype V] (hs : ∀ a b, q a b = q b a)
    (ht : t.DisjointSubtrees) (hu : t.leaves = univ)
    (hstrict : ∀ A ∈ t.sides, StrictOn q S A) : Good q S := by
  intro r hr a ha b hb c hc hab hac hbc
  letI : Nontrivial V := ⟨a,b,hab⟩
  obtain ⟨w,hw,hl,hsub⟩ := t.at_anchor ht hu r
  have hclean : S.erase r ⊆ w.leaves := by
    rw [hl]
    exact erase_subset_erase r (subset_univ S)
  have hrw : r ∉ w.leaves := by simp [hl]
  have hsw : ∀ A ∈ w.subtrees, StrictOn q S A := fun A h => hstrict A (hsub h)
  have hcl (x y z : V) := @close_iff V _ q S r w hs hr hw hclean hrw hsw x y z
  have hlam : RootedClusters.Laminar w.subtrees := BinTree.subtrees_laminar hw
  have habc := hcl a b c ha hb hc hab hac hbc
  constructor
  · rw [habc,hcl b a c hb ha hc hab.symm hbc hac,hcl a c b ha hc hb hac hab hbc.symm,
      hcl b c a hb hc ha hbc hab.symm hac.symm]
    exact ⟨RootedClusters.close_symm,
      TreeClusters.close_triple hw (hclean ha) (hclean hb) (hclean hc) hab hac hbc,
      fun h => (RootedClusters.close_exclusive hlam h).1⟩
  intro d hd had hbd hcd
  rw [habc,hcl a c d ha hc hd hac had hcd,hcl a b d ha hb hd hab had hbd,
    hcl b c d hb hc hd hbc hbd hcd,hcl a d c ha hd hc had hac hcd.symm,
    hcl b d c hb hd hc hbd hbc hcd.symm]
  refine ⟨RootedClusters.close_trans hlam,RootedClusters.close_join hlam,?_⟩
  intro h₁ h₂
  obtain ⟨A,hA,haA,hbA,hcA,hdA⟩ := RootedClusters.close_single_set hlam h₁ h₂
  exact wins_of_strict hs (hsw A hA) (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    (mem_of_mem_erase hc) (mem_of_mem_erase hd) haA hbA hcA hdA hab hcd

#print axioms close_iff
#print axioms clusters_unique
#print axioms good_of_tree
end TourDecomposition.Quartet
