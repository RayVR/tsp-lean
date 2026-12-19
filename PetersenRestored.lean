import PetersenTours

/-!
# Restoring one rail of a Petersen matching

Each Petersen perfect matching has five edges. The complement has two cycles.
Each matching edge joins these cycles.
-/

namespace Petersen

open Finset RailBridge.Subdivision

noncomputable section

private theorem same_of_edgeEnd_eq : ∀ p q : Port,
    edgeEnd p = edgeEnd q → Same rotor p q := by
  intro p q
  fin_cases p <;> fin_cases q <;> simp only [Same] <;> decide

private theorem cap_eq {f : Port → Bool} (hcap : ∀ p, f p = f (rotor p))
    {p q : Port} (h : edgeEnd p = edgeEnd q) : f p = f q := by
  rcases same_of_edgeEnd_eq p q h with h | h | h
  · exact congrArg f h
  · exact (hcap p).trans (congrArg f h)
  · exact (hcap p).trans ((hcap (rotor p)).trans (congrArg f h))

private theorem edgeEnd_surjective : Function.Surjective edgeEnd := by
  decide +kernel

private def portAt (v : City) : Port := Classical.choose (edgeEnd_surjective v)

@[simp] private theorem edgeEnd_portAt (v : City) : edgeEnd (portAt v) = v :=
  Classical.choose_spec (edgeEnd_surjective v)

private def restoreOuter (D : Finset Edge) : Finset (Fin 5) :=
  univ.filter fun i ↦ outerEdge i ∈ D

private def restoreInner (D : Finset Edge) : Finset (Fin 5) :=
  univ.filter fun i ↦ innerEdge i ∈ D

private theorem restore_shape :
    ∀ (S O H : Finset (Fin 5)),
      (∀ i : Fin 5,
        (if i ∈ O then 1 else 0) +
            (if i - 1 ∈ O then 1 else 0) +
            (if i ∈ S then 1 else 0) = 1) →
      (∀ i : Fin 5,
        (if i ∈ H then 1 else 0) +
            (if i - 2 ∈ H then 1 else 0) +
            (if i ∈ S then 1 else 0) = 1) →
      (S = univ ∧ O = ∅ ∧ H = ∅) ∨
        ∃ i : Fin 5,
          S = {i} ∧ O = {i + 1, i + 3} ∧ H = {i + 1, i + 2} := by
  decide

private theorem restore_code_injective {D E : Finset Edge}
    (hs : spokeSet D = spokeSet E) (ho : restoreOuter D = restoreOuter E)
    (hi : restoreInner D = restoreInner E) : D = E := by
  have hs' (i : Fin 5) : spokeEdge i ∈ D ↔ spokeEdge i ∈ E := by
    simpa [spokeSet] using Finset.ext_iff.mp hs i
  have ho' (i : Fin 5) : outerEdge i ∈ D ↔ outerEdge i ∈ E := by
    simpa [restoreOuter] using Finset.ext_iff.mp ho i
  have hi' (i : Fin 5) : innerEdge i ∈ D ↔ innerEdge i ∈ E := by
    simpa [restoreInner] using Finset.ext_iff.mp hi i
  ext e
  fin_cases e <;>
    first
    | simpa [outerEdge] using ho' 0
    | simpa [outerEdge] using ho' 1
    | simpa [outerEdge] using ho' 2
    | simpa [outerEdge] using ho' 3
    | simpa [outerEdge] using ho' 4
    | simpa [spokeEdge] using hs' 0
    | simpa [spokeEdge] using hs' 1
    | simpa [spokeEdge] using hs' 2
    | simpa [spokeEdge] using hs' 3
    | simpa [spokeEdge] using hs' 4
    | simpa [innerEdge] using hi' 0
    | simpa [innerEdge] using hi' 1
    | simpa [innerEdge] using hi' 2
    | simpa [innerEdge] using hi' 3
    | simpa [innerEdge] using hi' 4

private theorem restore_allSpokes_code :
    spokeSet allSpokes = univ ∧
      restoreOuter allSpokes = ∅ ∧ restoreInner allSpokes = ∅ := by
  decide

private theorem restore_single_code (i : Fin 5) :
    spokeSet (singleSpokeFactor i) = {i} ∧
      restoreOuter (singleSpokeFactor i) = {i + 1, i + 3} ∧
      restoreInner (singleSpokeFactor i) = {i + 1, i + 2} := by
  fin_cases i <;> decide

private theorem restore_classification {D : Finset Edge} (hD : IsFactor D) :
    D = allSpokes ∨ ∃ i : Fin 5, D = singleSpokeFactor i := by
  have hshape := restore_shape (spokeSet D) (restoreOuter D) (restoreInner D)
    (fun i ↦ by simpa [restoreOuter, spokeSet] using hD.1 i)
    (fun i ↦ by simpa [restoreInner, spokeSet] using hD.2 i)
  rcases hshape with h | ⟨i, h⟩
  · left
    exact restore_code_injective (h.1.trans restore_allSpokes_code.1.symm)
      (h.2.1.trans restore_allSpokes_code.2.1.symm)
      (h.2.2.trans restore_allSpokes_code.2.2.symm)
  · right
    exact ⟨i, restore_code_injective (h.1.trans (restore_single_code i).1.symm)
      (h.2.1.trans (restore_single_code i).2.1.symm)
      (h.2.2.trans (restore_single_code i).2.2.symm)⟩

/-- Each Petersen factor is one of the six explicit factors. -/
theorem factor_eq_six {D : Finset Edge} (hD : IsFactor D) :
    ∃ j : Fin 6, D = sixFactors j := by
  rcases restore_classification hD with rfl | ⟨i, rfl⟩
  · exact ⟨0, rfl⟩
  · fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private theorem allSpokes_restored : ∀ i : Edge, i ∈ allSpokes →
    ∀ c : City → Bool,
      (∀ e, e ∉ allSpokes →
        c (edgeEnd (e, false)) = c (edgeEnd (e, true))) →
      c (edgeEnd (i, false)) = c (edgeEnd (i, true)) →
      ∀ u v, c u = c v := by
  decide +kernel

private theorem singleSpoke_restored : ∀ r : Fin 5, ∀ i : Edge,
    i ∈ singleSpokeFactor r → ∀ c : City → Bool,
      (∀ e, e ∉ singleSpokeFactor r →
        c (edgeEnd (e, false)) = c (edgeEnd (e, true))) →
      c (edgeEnd (i, false)) = c (edgeEnd (i, true)) →
      ∀ u v, c u = c v := by
  decide +kernel

/-- Each Petersen matching has five rails. -/
theorem matching_card {D : Finset Edge} (hD : Matching rotor D) : D.card = 5 := by
  rcases restore_classification ((matching_iff_factor D).mp hD) with rfl | ⟨i, rfl⟩
  · decide
  · fin_cases i <;> decide

/-- One restored matching rail connects the two cycles in the complement. -/
theorem matching_restore {D : Finset Edge} (hD : Matching rotor D) {i : Edge}
    (hi : i ∈ D) (f : Port → Bool)
    (hcap : ∀ p, f p = f (rotor p))
    (hout : ∀ j, j ∉ D → f (j, false) = f (j, true))
    (hin : f (i, false) = f (i, true)) :
    ∀ p q, f p = f q := by
  let c : City → Bool := fun v ↦ f (portAt v)
  have hport (p : Port) : f p = c (edgeEnd p) := by
    exact cap_eq hcap (edgeEnd_portAt (edgeEnd p)).symm
  have hedge (e : Edge) (he : e ∉ D) :
      c (edgeEnd (e, false)) = c (edgeEnd (e, true)) := by
    exact (hport (e, false)).symm.trans ((hout e he).trans (hport (e, true)))
  have hiedge : c (edgeEnd (i, false)) = c (edgeEnd (i, true)) := by
    exact (hport (i, false)).symm.trans (hin.trans (hport (i, true)))
  have hc : ∀ u v, c u = c v := by
    rcases restore_classification ((matching_iff_factor D).mp hD) with h | ⟨r, h⟩
    · subst D
      exact allSpokes_restored i hi c hedge hiedge
    · subst D
      exact singleSpoke_restored r i hi c hedge hiedge
  intro p q
  exact (hport p).trans ((hc _ _).trans (hport q).symm)

#print axioms factor_eq_six
#print axioms matching_card
#print axioms matching_restore

end

end Petersen
