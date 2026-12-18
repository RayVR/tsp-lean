import SharpRadii
import RadiusPruning

/-!
# The strict radius bound

Three terminal shores make the general radius bound strict.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A laminar system with three terminal shores has strictly less than twice its radius sum. -/
theorem complete_radius_sum {U : V → V → V → ℝ} (hu : TripleWeights U)
    (f : V → V → ℕ)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (r : V) (L : Multiset (Finset V)) (b : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hzero : ∀ i j, f i j = 0 → lengthSum L i j ≤ b i + b j)
    (ht : 3 ≤ (terminalSides L).card) :
    L.card < 2 * ∑ i, b i := by
  have hproper : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ := by
    intro S hS
    exact ⟨(hm S hS).1.proper.1, (hm S hS).1.proper.2⟩
  have hle := radius_sum_bound hu.feasible f hcost L hproper b hzero
  by_cases hstrict : L.card < 2 * ∑ i, b i
  · exact hstrict
  have heq : L.card = 2 * ∑ i, b i := Nat.le_antisymm hle (not_lt.mp hstrict)
  have hz (A : Finset V) (hA : terminalSide L A) : ∃ i ∈ A, b i = 0 := by
    exact terminal_radius_zero hu.feasible f hcost L (fun S hS ↦ (hm S hS).1)
      b hzero heq (mem_terminalSides.mpr hA)
  exact strict_radius_sum hu f hcost r L b hm hl hzero hz ht

#print axioms complete_radius_sum

end
end HalfCuts
