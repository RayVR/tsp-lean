import ManyPairs.ExchangeRows
import ManyPairs.LiftEven

/-!
# Balance an exterior incidence family
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {E J : Type} [DecidableEq E] [Fintype J] [DecidableEq J]

/-- Split the active edges while the prescribed symmetric difference has even incidence. -/
theorem exterior_balance [Fintype E] {D X : Finset E} (hx : X ⊆ D) (s : J → Finset E)
    (hs : ∀ j, s j ⊆ D) (he : ∀ j, Even (s j).card)
    (htwo : ∀ e ∈ D, (univ.filter fun j => e ∈ s j).card = 2) :
    ∃ Y ⊆ D, (∀ j, Even ((X ∆ Y) ∩ s j).card) ∧ ∀ j,
      4 ≤ (s j).card →
        (Y ∩ s j).Nonempty ∧ ((D \ Y) ∩ s j).Nonempty := by
  choose a b hab hp using fun e : ↥D => card_eq_two.mp (htwo e.val e.property)
  let g : ↥D → J × J := fun e => (a e, b e)
  have hloop (e : ↥D) : (g e).1 ≠ (g e).2 := hab e
  have hstar (j : J) : star g j = univ.filter fun e : ↥D => e.val ∈ s j := by
    ext e
    have hj : e.val ∈ s j ↔ j = a e ∨ j = b e := by
      constructor
      · intro hes
        have hm : j ∈ univ.filter fun k => e.val ∈ s k := by simp [hes]
        rw [hp e] at hm
        simpa using hm
      · intro hj'
        have hm : j ∈ ({a e, b e} : Finset J) := by simpa using hj'
        rw [← hp e] at hm
        simpa using hm
    simp only [star, mem_filter, mem_univ, true_and, g]
    rw [hj]
    by_cases ha' : a e = j
    · have hb' : b e ≠ j := fun h => hab e (ha'.trans h.symm)
      simp [ha', hb']
    · by_cases hb' : b e = j
      · simp [ha', hb']
      · constructor
        · intro h
          simp [ha', hb'] at h
        · rintro (h | h)
          · exact (ha' h.symm).elim
          · exact (hb' h.symm).elim
  have hrestrict {T : Finset E} (ht : T ⊆ D) :
      (univ.filter fun e : ↥D => e.val ∈ T).image Subtype.val = T := by
    rw [← filter_image (p := fun e => e ∈ T), univ_eq_attach, attach_image_val,
      filter_mem_eq_inter,inter_eq_right.mpr ht]
  have hstar_image (j : J) : (star g j).image Subtype.val = s j := by
    rw [hstar,hrestrict (hs j)]
  have hstar_card (j : J) : (star g j).card = (s j).card := by
    rw [← hstar_image j, card_image_of_injective _ Subtype.val_injective]
  have hfull : EvenState g univ := even_of_even_degrees fun j => by
    rw [univ_inter, hstar_card]
    exact he j
  let X' : Finset ↥D := univ.filter fun e => e.val ∈ X
  obtain ⟨Y', _, hparity, hcover⟩ :=
    balance_preserving_parity hloop hfull (subset_univ X')
  let Y : Finset E := Y'.image Subtype.val
  have hYD : Y ⊆ D := by
    intro e heY
    obtain ⟨d, _, rfl⟩ := mem_image.mp heY
    exact d.property
  have hXimage : X'.image Subtype.val = X := hrestrict hx
  have hdelta_image : (X' ∆ Y').image Subtype.val = X ∆ Y := by
    rw [image_symmDiff X' Y' Subtype.val_injective, hXimage]
  have hcomp_image : ((univ : Finset ↥D) \ Y').image Subtype.val = D \ Y := by
    rw [image_sdiff _ _ Subtype.val_injective,univ_eq_attach,attach_image_val]
  have hinter (A : Finset ↥D) (j : J) :
      ((A.image Subtype.val) ∩ s j).card = (A ∩ star g j).card := by
    rw [← hstar_image j,← image_inter _ _ Subtype.val_injective,
      card_image_of_injective _ Subtype.val_injective]
  refine ⟨Y, hYD, ?_, ?_⟩
  · intro j
    rw [← hdelta_image, hinter]
    exact CycleMidpoint.degree_even hparity j
  · intro j hj
    have hc := hcover j (by rw [univ_inter, hstar_card]; exact hj)
    constructor
    · rw [← card_pos, hinter]
      exact card_pos.mpr hc.1
    · rw [← hcomp_image, ← card_pos, hinter]
      exact card_pos.mpr hc.2

#print axioms exterior_balance

end
end RailBridge.Paired
