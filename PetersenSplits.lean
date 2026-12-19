import LineCore
import PetersenChains

/-!
# An impossible split for three Eulerian multigraphs

The vertices of the line graph are the fifteen Petersen edges.
Each incidence pair comes from one endpoint in the Petersen graph.
This split gives a counterexample to Conjecture 13(i) of the third version of the paper
on bounded excess (doi:10.5281/zenodo.24971816).
-/

namespace Petersen

open Finset RailBridge.Subdivision RailBridge.Subdivision.LineCore

/-- The 30 indexed edges have distinct unordered endpoint pairs. -/
theorem simple_core : ∀ p q : Port,
    (p.1 = q.1 ∧ (rotor p).1 = (rotor q).1) ∨
    (p.1 = (rotor q).1 ∧ (rotor p).1 = q.1) → p = q := by
  decide +kernel

theorem line_graph :
    Fintype.card Edge = 15 ∧ Fintype.card Port = 30 ∧
    (∀ p, p.1 ≠ (rotor p).1) ∧
    (∀ g : Edge → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : Port => g p.1 ≠ g (rotor p).1).card) ∧
    ∀ i, (side rotor (i, false)).card = 2 ∧ (side rotor (i, true)).card = 2 ∧
      Disjoint (side rotor (i, false)) (side rotor (i, true)) ∧
      side rotor (i, false) ∪ side rotor (i, true) = incident rotor i ∧
      (incident rotor i).card = 4 :=
  ⟨by simp [Edge], by simp [Port, Edge], rotor_ne, rotor_four,
    LineCore.split rotor_ne rotor_three⟩

/-- The split permits six members. Each odd multiple of three fails. -/
theorem split_cover_iff_even (k : ℕ) : SplitCover rotor k ↔ Even k :=
  (split_cover_iff rotor_ne rotor_three rotor_four).trans (cover_iff_even k)

/-- The parity condition alone fails. The proof permits arbitrary natural
multiplicities and disconnected multigraphs. -/
theorem no_three_even (f : Fin 3 → Port → ℕ)
    (he : ∀ j i, Even (∑ e ∈ incident rotor i, f j e)) :
    ∃ i, (univ.filter fun j => Odd (∑ e ∈ side rotor (i, false), f j e)).card < 2 := by
  by_contra! h
  have hc := cover_of_parities (k := 1) rotor_ne rotor_three f he h
  exact (by decide : ¬ Even 1) (cover_even hc)

theorem no_three_cover : ¬ SplitCover rotor 1 := by
  rw [split_cover_iff_even]
  decide

#print axioms simple_core
#print axioms line_graph
#print axioms split_cover_iff_even
#print axioms no_three_even
#print axioms no_three_cover

end Petersen
