import ParityShore
import TriangleMeasure

/-!
# Majority mass at one label

A label in a large shore receives two units from majority triples or the shore
allowance.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

private def touches (A : Finset V) (a b c : V) : ℝ :=
  if a ∈ A ∨ b ∈ A ∨ c ∈ A then 1 else 0

omit [Fintype V] in
private theorem one_label_pointwise {A : Finset V} {i a b c : V}
    (hi : i ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (hits {i} a b c : ℝ) ≤
      touches A a b c - touches (A.erase i) a b c +
        (if (i = a ∨ i = b ∨ i = c) ∧ 2 ≤ hits A a b c then 1 else 0) := by
  by_cases hai : a = i <;> by_cases hbi : b = i <;> by_cases hci : c = i <;>
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A <;>
      simp_all [touches, hits]
  all_goals positivity

private theorem twice_weigh_touches (U : V → V → V → ℝ) (A : Finset V) :
    2 * weigh U (touches A) = FractionalCuts.TripleWeights.incidentMass U A := by
  change 2 * ((∑ a, ∑ b, ∑ c,
    (if a ∈ A ∨ b ∈ A ∨ c ∈ A then 1 else 0) * U a b c) / 2) =
      ∑ a, ∑ b, ∑ c, if a ∈ A ∨ b ∈ A ∨ c ∈ A then U a b c else 0
  simp_rw [ite_mul, one_mul, zero_mul]
  ring

/-- One label receives two units of majority mass and shore allowance. -/
theorem one_label_mass (hu : TripleWeights U) {A : Finset V} (ha : large A)
    {i : V} (hi : i ∈ A) :
    2 ≤ weigh U (fun a b c ↦
      if (i = a ∨ i = b ∨ i = c) ∧ 2 ≤ hits A a b c then 1 else 0) +
        spare U A := by
  let E := A.erase i
  let M : V → V → V → ℝ := fun a b c ↦
    if (i = a ∨ i = b ∨ i = c) ∧ 2 ≤ hits A a b c then 1 else 0
  have hEcard : E.card + 1 = A.card := by
    simpa [E] using card_erase_add_one hi
  have hEne : E.Nonempty := by
    change (A.erase i).Nonempty
    rw [erase_nonempty hi]
    exact one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) ha.1)
  have hEcomp : 2 ≤ Eᶜ.card := by
    refine ha.2.trans (card_le_card ?_)
    exact compl_subset_compl.mpr (erase_subset i A)
  have hAupper : weigh U (touches A) ≤ (A.card : ℝ) + 2 + spare U A := by
    have hinc := hu.incident_mass_upper_strong A ha.1 ha.proper.2
    have htouch := twice_weigh_touches U A
    have hcut := spare_cut hu A
    rw [← htouch] at hinc
    linarith
  have hElower : (E.card : ℝ) + 2 ≤ weigh U (touches E) := by
    have hinc := hu.incident_mass_lower E hEne hEcomp
    have htouch := twice_weigh_touches U E
    rw [← htouch] at hinc
    linarith
  have hpoint (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (hits {i} a b c : ℝ) ≤ touches A a b c - touches E a b c + M a b c := by
    exact one_label_pointwise hi hab hac hbc
  have hmass := weigh_le_distinct hu hpoint
  have hleft : weigh U (fun a b c ↦ (hits {i} a b c : ℝ)) = 3 := by
    rw [weigh_hits hu]
    simp
  have hright : weigh U (fun a b c ↦
      touches A a b c - touches E a b c + M a b c) =
      weigh U (touches A) - weigh U (touches E) + weigh U M := by
    rw [show (fun a b c ↦ touches A a b c - touches E a b c + M a b c) =
      touches A - touches E + M by rfl]
    rw [map_add, map_sub]
  rw [hleft, hright] at hmass
  change 2 ≤ weigh U M + spare U A
  have hEcardReal : (E.card : ℝ) + 1 = A.card := by exact_mod_cast hEcard
  linarith

#print axioms one_label_mass

end
end HalfCuts
