import LinkPaths.Nested

/-!
# Triples across six-edge cuts

Use the two partitions of the exposed links as the sides of a
bipartite multigraph. Its edge colors specify all local labels.
The triples can cross arbitrarily many levels.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

variable {V E J K : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset E} {G : J → Finset E} {Z : K → Finset E}

/-- Keep the internal groups. The exposed links form any disjoint
groups of size at most three, with no restriction on their origins. -/
theorem Flexible.regroup (H : Flexible g G P)
    (hs : ∀ k, (Z k).card ≤ 3)
    (hd : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j)
    (hp : ∀ k, Z k ⊆ P) :
    GroupOrders g (Sum.elim (fun j => G j \ P) Z) := by
  obtain ⟨hG,h⟩ := H
  obtain ⟨z,⟨D,c,ho,hc,hD,he⟩,hZ⟩ := h.simultaneous (by decide) hs hd
  refine ⟨?_,D,c,ho,?_,?_⟩
  · rintro (i|i) (j|j) e hi hj
    · exact congrArg Sum.inl (hG _ _ _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)
    · exact ((mem_sdiff.mp hi).2 (hp _ hj)).elim
    · exact ((mem_sdiff.mp hj).2 (hp _ hi)).elim
    exact congrArg Sum.inr (hd _ _ _ hi hj)
  · rintro (j|k)
    · exact (hc j).mono sdiff_subset
    intro e hu f hv heq
    apply hZ k hu hv
    rw [← (he e (hp _ hu)).2,← (he f (hp _ hv)).2,heq]
  rintro (j|k) e hu
  · exact hD j (mem_sdiff.mp hu).1
  exact (he e (hp _ hu)).1

#print axioms Flexible.regroup

end
end RailBridge.SixBlock
