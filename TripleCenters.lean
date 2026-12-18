import TripleAnchor
import DirectedTriples

/-!
# Common centers for unit triple families

The general center theorem gives the unit orientation with one slot at each city.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A unit regular triple family has one common orientation for all deleted cities. -/
theorem unit_anchor (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (Finset.univ.filter fun i => v ∈ T i).card = 3)
    (hsparse : ∀ U : Finset V, 2 ≤ U.card → U ≠ Finset.univ →
      (Finset.univ.filter fun i => T i ⊆ U).card ≤ U.card - 2) :
    ∃ (h : V ≃ I) (f g : V → V),
      (∀ i, T (h i) = {i, f i, g i}) ∧
      (∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) ∧
      (∀ v, (Finset.univ.filter fun i => f i = v).card +
        (Finset.univ.filter fun i => g i = v).card = 2) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ Finset.univ.erase r →
        ∃ i, i ∈ S ∧
          ((f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r))) := by
  obtain ⟨h,f,g,hrow,hd,hheads,_,hdelete⟩ :=
    triple_anchor 1 (by omega) T hthree (by simpa using hdegree) (by simpa using hsparse)
  let e := (Equiv.prodUnique V (Fin 1)).symm
  refine ⟨e.trans h,f ∘ e,g ∘ e,fun i => hrow (e i),fun i => hd (e i),?_,?_⟩
  · intro v
    have hc (F : CenterSlot V 1 → V) :
        (univ.filter fun i => (F ∘ e) i = v).card = (univ.filter fun s => F s = v).card := by
      simp only [card_filter,Function.comp_apply]
      exact e.sum_comp (fun s => if F s = v then (1:ℕ) else 0)
    rw [hc f,hc g]
    simpa using hheads v
  intro r S hne hp
  obtain ⟨s,hs⟩ := card_pos.mp (hdelete r S hne hp)
  have hmem := mem_filter.mp hs
  refine ⟨e.symm s,hmem.2.1,?_⟩
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact hmem.2.2

/-- Each family of unit triples has a representation by two successors.
The arcs keep strong connectivity after deletion of one vertex. -/
theorem unit_orientation (C : Finset (Finset V))
    (hs : ∀ T ∈ C, T.card = 3)
    (hv : ∀ v, (C.filter fun T => v ∈ T).card = 3)
    (hsparse : ∀ A : Finset V, 2 ≤ A.card → A ≠ univ →
      (C.filter fun T => T ⊆ A).card + 2 ≤ A.card) :
    ∃ (h : V ≃ ↥C) (f g : V → V),
      (∀ i, (h i).val = {i, f i, g i}) ∧
      (∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i) ∧
      (∀ v, (univ.filter fun i => f i = v).card + (univ.filter fun i => g i = v).card = 2) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r)) := by
  have hc (P : Finset V → Prop) [DecidablePred P] :
      (univ.filter fun T : ↥C => P T.val).card = (C.filter P).card := by
    rw [card_filter,card_filter]
    exact (sum_subtype C (fun _ => Iff.rfl) (fun T => if P T then (1:ℕ) else 0)).symm
  apply unit_anchor (fun T : ↥C => T.val) (fun T => hs T.val T.property)
  · intro v
    exact (hc (fun T => v ∈ T)).trans (hv v)
  intro A hA hp
  exact (hc (fun T => T ⊆ A)).le.trans (Nat.le_sub_of_add_le (hsparse A hA hp))

#print axioms unit_anchor
#print axioms unit_orientation
end
end FractionalCuts
