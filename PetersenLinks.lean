import BlockCuts
import CableStar

/-!
# Petersen matching links

Each Petersen perfect matching has five edges. Its complement contains two cycles.
Each matching edge joins the two cycles.
-/

namespace Petersen.Blocks

open Finset RailBridge RailBridge.Paired RailBridge.Branch RailBridge.Subdivision
noncomputable section

/-- The five columns enumerate each of the six Petersen perfect matchings. -/
private def factorEdge : Fin 6 → Fin 5 → Edge := ![
  ![5, 6, 7, 8, 9],
  ![5, 1, 3, 11, 12],
  ![6, 2, 4, 12, 13],
  ![7, 3, 0, 13, 14],
  ![8, 4, 1, 14, 10],
  ![9, 0, 2, 10, 11]]

private theorem factorEdge_mem (j : Fin 6) (k : Fin 5) :
    factorEdge j k ∈ sixFactors j := by
  fin_cases j <;> fin_cases k <;> decide

private def factorIndex (i : Fin 30) : Fin 6 := ⟨i.val / 5, by omega⟩

private def edgeIndex (i : Fin 30) : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

private def factorComplement (i : Fin 30) : Finset Edge :=
  (sixFactors (factorIndex i))ᶜ

private def factorLink (i : Fin 30) : Finset Edge :=
  {factorEdge (factorIndex i) (edgeIndex i)}

private theorem factor_matching (j : Fin 6) : Matching rotor (sixFactors j) :=
  (matching_iff_factor _).mpr (by
    fin_cases j
    · exact allSpokes_isFactor
    all_goals exact singleSpokeFactor_isFactor _)

private theorem cable_edge (e : Edge) :
    cable incidence e = (edgeEnd (e, false), edgeEnd (e, true)) := by
  exact Prod.ext (incidence_symm_city _) (incidence_symm_city _)

private theorem complement_degree (j : Fin 6) (b : City) :
    ((sixFactors j)ᶜ ∩ star (cable incidence) b).card = 2 := by
  rw [cable_degree incidence_distinct]
  fin_cases j <;> fin_cases b <;> decide +kernel

private theorem restored_connected (j : Fin 6) (e : Edge) (he : e ∈ sixFactors j) :
    Connected (cable incidence) ((sixFactors j)ᶜ ∪ {e}) := by
  have hD := factor_matching j
  intro f hf u v
  have hsur : ∀ w : City, ∃ p : Port, edgeEnd p = w := by decide +kernel
  obtain ⟨p, rfl⟩ := hsur u
  obtain ⟨q, rfl⟩ := hsur v
  apply matching_restore hD he (fun p => f (edgeEnd p))
  · intro p
    rw [edgeEnd_rotor]
  · intro a ha
    have hmem : a ∈ (sixFactors j)ᶜ ∪ {e} := by simp [ha]
    have hflat := hf a hmem
    simpa only [cable_edge] using hflat
  · have hmem : e ∈ (sixFactors j)ᶜ ∪ {e} := by simp
    have hflat := hf e hmem
    simpa only [cable_edge] using hflat

/-- In the thirty rows, each core edge serves as a connector in two rows. -/
theorem petersen_links :
    ∃ (A R : Fin 30 → Finset Edge),
      (∀ i b, (A i ∩ star (cable incidence) b).card = 2) ∧
      (∀ i, Connected (cable incidence) (A i ∪ R i)) ∧
      ∀ e, (univ.filter fun i => e ∈ R i).card = 2 := by
  refine ⟨factorComplement, factorLink, ?_, ?_, ?_⟩
  · intro i b
    exact complement_degree (factorIndex i) b
  · intro i
    exact restored_connected (factorIndex i) _
      (factorEdge_mem (factorIndex i) (edgeIndex i))
  · intro e
    fin_cases e <;> decide +kernel

#print axioms petersen_links

end
end Petersen.Blocks
