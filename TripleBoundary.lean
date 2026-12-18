import TripleFactors
import TightExtreme

/-!
# Boundary rows of a tight triple

Each city of a tight triple carries between one quarter and one half of the cut weight.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem tight_triple_boundary_bounds {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 5 ≤ Fintype.card V) (S : Finset V) (hcard : S.card = 3)
    (hm : tripleMass U S = 2) (v : V) (hv : v ∈ S) :
    2 * (∑ b ∈ Sᶜ, used U v b) ≤ cutWeight (used U) S ∧
    cutWeight (used U) S ≤ 4 * (∑ b ∈ Sᶜ, used U v b) := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp (show (S.erase v).card = 2 by
    rw [card_erase_of_mem hv,hcard])
  have hna : v ∉ ({a,b} : Finset V) := h ▸ not_mem_erase _ _
  simp only [mem_insert,mem_singleton,not_or] at hna
  have hva := hna.1
  have hvb := hna.2
  have he : S = {v,a,b} := by rw [← h,insert_erase hv]
  have hlo : 1/3 ≤ used U a b := by
    rw [he,tripleMass_three hu.arms hu.centers hu.diag hva hvb hab] at hm
    have habv : U a b v = U v a b := (hu.arms a b v).trans (hu.centers a v b)
    have hh : (1:ℝ)/3 = U a b v := by linarith
    rw [hh]
    exact single_le_sum (f := U a b) (fun _ _ => hu.nonneg _ _ _) (mem_univ v)
  let d := fun i => ∑ j ∈ Sᶜ, used U i j
  have hrow (i : V) : used U i v + (used U i a + used U i b) + d i = 2 := by
    have hr := hu.degree i
    rw [← sum_add_sum_compl S,he] at hr
    simpa [d,he,hva,hvb,hab] using hr
  have hd : cutWeight (used U) S = d v + (d a + d b) := by
    change (∑ i ∈ S, d i) = _
    rw [he]
    simp [hva,hvb,hab]
  have ha := hrow a
  have hb := hrow b
  have hv' := hrow v
  rw [hu.diagonal,hu.symmetric a v] at ha
  rw [hu.diagonal,hu.symmetric b v,hu.symmetric b a] at hb
  rw [hu.diagonal] at hv'
  rw [hd]
  change 2 * d v ≤ _ ∧ _ ≤ 4 * d v
  have h4 : 4 ≤ Fintype.card V := by omega
  constructor <;> linarith [hu.edge_bound h4 a b,hu.edge_bound h4 v a,hu.edge_bound h4 v b]

#print axioms tight_triple_boundary_bounds
end
end FractionalCuts
