import TripleCenters
import TourCertificate

/-!
# The projection of a family of unit triples

Each triple supplies each of its three edges with weight one third.
The choice of centers has no effect on the projected edge table.
-/

namespace FractionalCuts
open Finset CutObjectives

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The multiplicity of each edge divided by three. -/
def unitProjection (C : Finset (Finset V)) (u v : V) : ℝ :=
  if u = v then 0 else ((C.filter fun T => u ∈ T ∧ v ∈ T).card : ℝ) / 3

omit [Fintype V] in
private theorem indicator_three {i a b u v : V} (hi : i ≠ a) (hj : i ≠ b)
    (hab : a ≠ b) (huv : u ≠ v) :
    edgeInd u v i a + edgeInd u v i b + edgeInd u v a b =
      if u ∈ ({i,a,b} : Finset V) ∧ v ∈ ({i,a,b} : Finset V) then 1 else 0 := by
  by_cases hu : u ∈ ({i,a,b} : Finset V)
  · by_cases hv : v ∈ ({i,a,b} : Finset V)
    · rw [if_pos ⟨hu,hv⟩]
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | contradiction | simp_all [edgeInd, ne_eq, eq_comm]
    rw [if_neg (fun he => hv he.2)]
    simp only [mem_insert,mem_singleton,not_or] at hv
    simp [edgeInd,Ne.symm hv.1,Ne.symm hv.2.1,Ne.symm hv.2.2]
  rw [if_neg (fun he => hu he.1)]
  simp only [mem_insert,mem_singleton,not_or] at hu
  simp [edgeInd,Ne.symm hu.1,Ne.symm hu.2.1,Ne.symm hu.2.2]

/-- The directed representation preserves all edge weights. -/
theorem centered_projection (C : Finset (Finset V)) (h : V ≃ ↥C) (f g : V → V)
    (hr : ∀ i, (h i).val = {i, f i, g i})
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hv : ∀ v, (univ.filter fun i => f i = v).card + (univ.filter fun i => g i = v).card = 2)
    (he : ∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r)) :
    unitProjection C = used (directedTriples f g) := by
  have hu := directed_triples_weights f g hd hv he
  funext u v
  by_cases huv : u = v
  · subst v
    simp [unitProjection,hu.diagonal]
  rw [unitProjection,if_neg huv,← objective_edge_value hu.symmetric,
    directed_triples_objective f g hd hv he _ (edgeInd_symm u v)]
  have hterm (i) :
      edgeInd u v i (f i) + edgeInd u v i (g i) + edgeInd u v (f i) (g i) =
        if u ∈ (h i).val ∧ v ∈ (h i).val then 1 else 0 := by
    rw [hr]
    exact indicator_three (hd i).1 (hd i).2.1 (hd i).2.2 huv
  simp_rw [hterm]
  let w (T : Finset V) : ℝ := if u ∈ T ∧ v ∈ T then 1 else 0
  have hsum : (∑ i, w (h i).val) = ∑ T ∈ C, w T :=
    (h.sum_comp (fun t => w t.val)).trans (sum_subtype C (fun _ => Iff.rfl) w).symm
  change _ = 1 / 3 * ∑ i, w (h i).val
  rw [hsum]
  unfold w
  rw [sum_boole]
  ring

/-- The symmetric triple constraints hold for all unit inputs. -/
theorem unit_projection (C : Finset (Finset V))
    (hs : ∀ T ∈ C, T.card = 3)
    (hv : ∀ v, (C.filter fun T => v ∈ T).card = 3)
    (hsparse : ∀ A : Finset V, 2 ≤ A.card → A ≠ univ →
      (C.filter fun T => T ⊆ A).card + 2 ≤ A.card) :
    ∃ U, TripleWeights U ∧ unitProjection C = used U := by
  obtain ⟨h,f,g,hr,hd,hdeg,hexp⟩ := unit_orientation C hs hv hsparse
  exact ⟨_,directed_triples_weights f g hd hdeg hexp,
    centered_projection C h f g hr hd hdeg hexp⟩

#print axioms unit_projection
#print axioms centered_projection

end
end FractionalCuts
