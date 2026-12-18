import BridgeExchange

/-!
# One missing edge and two sets of candidate edges

Suppose one more edge suffices for connectivity.
If the union of two sets of edges suffices, one of the two sets suffices.
-/

namespace RailBridge

open Finset

theorem one_repair {V E : Type} [DecidableEq E] {d : E → V × V}
    {S A B : Finset E} {e : E} (h : Connected d (insert e S))
    (hab : Connected d (S ∪ (A ∪ B))) :
    Connected d (S ∪ A) ∨ Connected d (S ∪ B) := by
  by_cases hs : Connected d S
  · exact Or.inl (connected_mono hs subset_union_left)
  obtain ⟨i,hi,_,_,hi'⟩ := transfer_edge (G := ∅) (Subset.refl S) hab
    (by simpa using h : Connected d (insert e S ∪ ∅)) (by simpa using hs)
  rw [insert_empty_eq] at hi'
  rcases mem_union.mp hi with ha|hb
  · exact Or.inl (connected_mono hi' (union_subset_union Subset.rfl (singleton_subset_iff.mpr ha)))
  · exact Or.inr (connected_mono hi' (union_subset_union Subset.rfl (singleton_subset_iff.mpr hb)))

#print axioms one_repair

end RailBridge
