import DisjointCompletions
import TwoBlocks

/-!
# A partition of the second permutation

For one reserve cycle, all partitions of the first cycle work.
For two reserve cycles, put a cross edge in each part.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem cap_repairs (A B : Equiv.Perm I) (P : Finset I)
    (hcycleA : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ i, f i = true ∧ f (A i) = false)
    (hx : Connected (capEnds A B) (capSet false P ∪ capSet true univ))
    (hy : Connected (capEnds A B) (capSet false Pᶜ ∪ capSet true univ))
    (hjoin : ∀ b ∈ capSet true univ, ∃ e,
      Connected (capEnds A B) (insert e ((capSet true univ).erase b))) :
    ∃ F : Finset I, Connected (capEnds A B) (capSet false P ∪ capSet true F) ∧
      Connected (capEnds A B) (capSet false Pᶜ ∪ capSet true Fᶜ) := by
  have hxy : Connected (capEnds A B) (capSet false P ∪ capSet false Pᶜ) := by
    rw [capSet_compl_union]
    exact one_cap_connected A B false hcycleA
  obtain ⟨R, hr, h₁, h₂⟩ := disjoint_completions _ _ _ hxy hx hy hjoin
  let F := univ.filter fun i => (true, i) ∈ R
  have heq : capSet true F = R := by
    ext ⟨b, i⟩
    have hmem : (b, i) ∈ R → b = true := fun h => (mem_capSet.mp (hr h)).1
    cases b
    · exact iff_of_false (fun h => Bool.false_ne_true (mem_capSet.mp h).1)
        (fun h => Bool.false_ne_true (hmem h))
    · simp [F, mem_capSet]
  have hcompl : capSet true Fᶜ = capSet true univ \ R := by
    rw [← heq]
    ext e
    simp only [mem_capSet, mem_compl, mem_sdiff, mem_univ]
    tauto
  exact ⟨F, by rwa [heq], by rwa [hcompl]⟩

/-- Each partition works for two Hamiltonian cycles. -/
theorem cycle_repairs (A B : Equiv.Perm I) (P : Finset I)
    (hcycleA : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ i, f i = true ∧ f (A i) = false)
    (hcycleB : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ i, f i = true ∧ f (B i) = false) :
    ∃ F : Finset I, Connected (capEnds A B) (capSet false P ∪ capSet true F) ∧
      Connected (capEnds A B) (capSet false Pᶜ ∪ capSet true Fᶜ) := by
  have hb := one_cap_connected A B true hcycleB
  apply cap_repairs A B P hcycleA (connected_mono hb subset_union_right)
    (connected_mono hb subset_union_right)
  intro b h
  exact ⟨b, connected_mono (one_cap_erase A B true hcycleB b h) (subset_insert _ _)⟩

/-- With two cycles, one cross edge in each part suffices. -/
theorem block_repairs (A B : Equiv.Perm I) (P : Finset I)
    (hcycleA : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      ∃ i, f i = true ∧ f (A i) = false)
    (g : I → Bool)
    (hblocks : ∀ f : I → Bool, (∀ i, f i = f (B i)) →
      ∀ i j, g i = g j → f i = f j)
    {i j : I} (hi : g i ≠ g (A i)) (hj : g j ≠ g (A j))
    (hiP : i ∈ P) (hjP : j ∉ P) :
    ∃ F : Finset I, Connected (capEnds A B) (capSet false P ∪ capSet true F) ∧
      Connected (capEnds A B) (capSet false Pᶜ ∪ capSet true Fᶜ) := by
  apply cap_repairs A B P hcycleA
    (one_edge_connects_two_blocks A B g hblocks P i hiP hi)
    (one_edge_connects_two_blocks A B g hblocks Pᶜ j (mem_compl.mpr hjP) hj)
  rintro ⟨b, t⟩ hb
  obtain rfl : b = true := (mem_capSet.mp hb).1
  exact ⟨(false, i), one_edge_connects_after_delete A B g hblocks i t hi⟩

#print axioms cycle_repairs
#print axioms block_repairs

end
end RailBridge
