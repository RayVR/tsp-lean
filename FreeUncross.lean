import SplitUncross

/-!
# Rooted reduction of an arbitrary family of cuts
-/

namespace HalfCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Uncrossing preserves the number of cuts and cannot increase a distance. -/
theorem laminar_reduction (r : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ) :
    ∃ K : Multiset (Finset V), K.card = M.card ∧
      (∀ S ∈ K, S.Nonempty ∧ r ∉ S) ∧
      (∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      ∀ a b, lengthSum K a b ≤ lengthSum M a b := by
  obtain ⟨L,hl,hL,hD⟩ := orient_splits r M hm
  obtain ⟨K,hk,hn,hc,_,_,hle⟩ := uncross r L hL
  exact ⟨K,hk.trans hl,hn,hc,by simpa only [hD] using hle⟩

#print axioms laminar_reduction
end
end HalfCuts
