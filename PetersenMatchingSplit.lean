import PetersenRestored

/-!
# The two cycles in a Petersen complement

The complement of each Petersen perfect matching has two components.
An edge connects these components if and only if it is in the matching.
-/

namespace Petersen

open Finset RailBridge.Subdivision

noncomputable section

private def splitCity : Fin 6 → City → Bool := ![
  ![true, true, true, true, true, false, false, false, false, false],
  ![true, true, false, false, true, false, true, false, false, true],
  ![true, true, true, false, false, true, false, true, false, false],
  ![true, false, false, false, true, true, false, true, false, true],
  ![true, true, false, false, false, true, true, false, true, false],
  ![true, false, false, true, true, true, false, false, true, false]]

private theorem sixFactor_split (j : Fin 6) :
    PathSubtour.Nonconstant (fun p : Port ↦ splitCity j (edgeEnd p)) ∧
      ∀ i : Edge, splitCity j (edgeEnd (i, false)) ≠
        splitCity j (edgeEnd (i, true)) ↔ i ∈ sixFactors j := by
  constructor
  · fin_cases j
    · exact ⟨(0, false), (10, false), by decide⟩
    · exact ⟨(0, false), (2, false), by decide⟩
    · exact ⟨(0, false), (3, false), by decide⟩
    · exact ⟨(0, false), (1, false), by decide⟩
    · exact ⟨(0, false), (2, false), by decide⟩
    · exact ⟨(0, false), (1, false), by decide⟩
  · intro i
    fin_cases j <;> fin_cases i <;> decide

/-- A Petersen matching separates the two five-cycles in its complement. -/
theorem matching_split {D : Finset Edge} (hD : Matching rotor D) :
    ∃ g : Port → Bool,
      PathSubtour.Nonconstant g ∧
      (∀ p, g p = g (rotor p)) ∧
      ∀ i, g (i, false) ≠ g (i, true) ↔ i ∈ D := by
  obtain ⟨j, rfl⟩ := factor_eq_six ((matching_iff_factor _).mp hD)
  obtain ⟨hn, hh⟩ := sixFactor_split j
  refine ⟨fun p ↦ splitCity j (edgeEnd p), hn, ?_, hh⟩
  intro p
  change splitCity j (edgeEnd p) = splitCity j (edgeEnd (rotor p))
  rw [edgeEnd_rotor]

/-- The nonmatching rails preserve the two complementary cycles. -/
theorem matching_split_outside {D : Finset Edge} (hD : Matching rotor D) :
    ∃ g : Port → Bool,
      PathSubtour.Nonconstant g ∧
      (∀ p, g p = g (rotor p)) ∧
      ∀ i, i ∉ D → g (i, false) = g (i, true) := by
  obtain ⟨g, hn, hR, hDg⟩ := matching_split hD
  refine ⟨g, hn, hR, ?_⟩
  intro i hi
  exact not_ne_iff.mp fun hne ↦ hi ((hDg i).mp hne)

#print axioms matching_split
#print axioms matching_split_outside

end

end Petersen
