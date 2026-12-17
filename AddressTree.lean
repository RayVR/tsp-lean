import TreeAddresses
import TreeOrder

namespace TourDecomposition
open TreeBalance Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discard empty prefixes and contract nodes with only one child.
Each subtree of the result is a prefix class of the initial addresses. -/
theorem prefix_tree (a : V → ℕ) (H : ℕ) (hi : Function.Injective a)
    (ho : ∀ v, a v < 2^H) (hne : Nonempty V) :
    ∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
      ∀ P ∈ t.subtrees, ∃ d ≤ H, ∀ z ∈ P,
        P = univ.filter (fun v => block a H d v = block a H d z) := by
  let cell := fun d j => univ.filter (fun v => block a H d v = j)
  have hc (v : V) (d j : ℕ) : v ∈ cell d j ↔ block a H d v = j := by simp [cell]
  have aux (m d j : ℕ) (he : d + m = H) (hp : (cell d j).Nonempty) :
      ∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = cell d j ∧
        ∀ P ∈ t.subtrees, ∃ i ≤ H, ∃ k, P = cell i k := by
    induction m generalizing d j with
    | zero =>
      have hd : d = H := by omega
      obtain ⟨v,hv⟩ := hp
      have hv' := (hc _ _ _).mp hv
      have hcell : {v} = cell d j := by
        ext w
        rw [mem_singleton,hc,← hv',hd]
        simpa [block] using (show a w = a v ↔ w = v from hi.eq_iff).symm
      refine ⟨.leaf v,trivial,hcell,?_⟩
      intro P hP
      rw [BinTree.subtrees,mem_singleton] at hP
      exact ⟨d,hd.le,j,hP.trans hcell⟩
    | succ m ih =>
      have hd : d+1 ≤ H := by omega
      have hs : cell d j = cell (d+1) (2*j) ∪ cell (d+1) (2*j+1) := by
        ext v
        rw [mem_union,hc,hc,hc,← prefix_div a H (show d ≤ d+1 by omega) hd]
        rw [show d + 1 - d = 1 by omega,pow_one]
        omega
      rw [hs] at hp ⊢
      by_cases hl : (cell (d+1) (2*j)).Nonempty
      · by_cases hr : (cell (d+1) (2*j+1)).Nonempty
        · obtain ⟨l,hl',el,pl⟩ := ih (d+1) _ (by omega) hl
          obtain ⟨r,hr',er,pr⟩ := ih (d+1) _ (by omega) hr
          refine ⟨.node l r,⟨?_,hl',hr'⟩,by rw [BinTree.leaves,el,er],?_⟩
          · rw [el,er]
            refine disjoint_left.mpr fun v h₁ h₂ => ?_
            rw [hc] at h₁ h₂
            omega
          · intro P hP
            rw [BinTree.subtrees,mem_insert,mem_union] at hP
            rcases hP with h|h|h
            · exact ⟨d,by omega,j,by rw [h,el,er,hs]⟩
            · exact pl _ h
            · exact pr _ h
        · rw [not_nonempty_iff_eq_empty.mp hr,union_empty]
          exact ih (d+1) _ (by omega) hl
      · rw [not_nonempty_iff_eq_empty.mp hl,empty_union] at hp ⊢
        exact ih (d+1) _ (by omega) hp
  have hroot : cell 0 0 = univ := eq_univ_of_forall fun v =>
    (hc _ _ _).mpr (by simp [block,Nat.div_eq_of_lt (ho v)])
  obtain ⟨v⟩ := hne
  obtain ⟨t,ht,hu,hp⟩ := aux H 0 0 (by omega) ⟨v,by rw [hroot]; simp⟩
  refine ⟨t,ht,hu.trans hroot,?_⟩
  intro P hP
  obtain ⟨d,hd,j,rfl⟩ := hp P hP
  refine ⟨d,hd,fun z hz => ?_⟩
  rw [(hc _ _ _).mp hz]

#print axioms prefix_tree
end TourDecomposition
