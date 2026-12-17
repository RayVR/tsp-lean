import TreeLeaves

/-!
# Split restriction to representatives

A zero split length gives the same membership in each set of the family.
The preimage of each proper set is proper.
Singleton splits then add the specified weights at each endpoint.
-/

namespace HalfCuts
open Finset

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [Fintype W] [DecidableEq W] in
private theorem mem_iff_of_lengthSum_eq_zero {L : Multiset (Finset V)} {u v : V}
    (h0 : lengthSum L u v = 0) {S : Finset V} (hS : S ∈ L) :
    u ∈ S ↔ v ∈ S := by
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hS
  rw [lengthSum_cons] at h0
  have ha : across S u v = 0 := by omega
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [across, hu, hv] at ha ⊢

/-- Preimages of proper splits and singleton splits give the specified lengths and total count. -/
theorem restrict_splits (hn : 3 ≤ Fintype.card W) (L : Multiset (Finset V))
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) (e : W → V)
    (he : ∀ v : V, ∃ w : W, lengthSum L (e w) v = 0) (q : W → ℕ) :
    ∃ M : Multiset (Finset W), (∀ S ∈ M, S.Nonempty ∧ S ≠ univ) ∧
      (∀ a b : W, a ≠ b → lengthSum M a b = lengthSum L (e a) (e b) + q a + q b) ∧
      M.card = L.card + ∑ a, q a := by
  let pull (S : Finset V) : Finset W := univ.filter fun a => e a ∈ S
  let N : Multiset (Finset W) := L.map pull
  have hp : ∀ T ∈ N, T.Nonempty ∧ T ≠ univ := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT
    obtain ⟨⟨v, hv⟩, hnu⟩ := hl S hS
    obtain ⟨w, hw⟩ := he v
    refine ⟨⟨w, by simp [pull, (mem_iff_of_lengthSum_eq_zero hw hS).mpr hv]⟩, fun h => hnu ?_⟩
    apply eq_univ_of_forall
    intro u
    obtain ⟨z, hz⟩ := he u
    have hzm : z ∈ pull S := h.symm ▸ mem_univ z
    exact (mem_iff_of_lengthSum_eq_zero hz hS).mp (mem_filter.mp hzm).2
  have hlen (a b : W) : lengthSum N a b = lengthSum L (e a) (e b) := by
    simp [N, lengthSum, Function.comp_def, pull, across]
  have hcard : N.card = L.card := Multiset.card_map _ _
  obtain ⟨M, hm, hml, hmc⟩ := add_singletons hn N hp q
  refine ⟨M, hm, ?_, ?_⟩
  · intro a b hab
    rw [hml a b hab, hlen]
  · rw [hmc, hcard]

#print axioms restrict_splits

end HalfCuts
