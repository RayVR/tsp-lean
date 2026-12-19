import StrictEventCounts

/-!
# Reading one scheduled event

An injective event schedule assigns at most one event to each copy.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : I → ℕ} {D : Finset I} {N : ℕ}

/-- The event assigned to one copy, if the copy has an event. -/
def scheduledEvent (slot : ↑(strictEvents L D) ↪ Fin N) (s : Fin N) :
    Option (StrictEvent L) :=
  if h : ∃ e, slot e = s then some h.choose.1 else none

theorem scheduledEvent_eq_some_iff (slot : ↑(strictEvents L D) ↪ Fin N)
    (s : Fin N) (z : StrictEvent L) :
    scheduledEvent slot s = some z ↔
      ∃ h : z ∈ strictEvents L D, slot ⟨z, h⟩ = s := by
  classical
  constructor
  · intro hz
    unfold scheduledEvent at hz
    split at hz
    next h =>
      have he : h.choose.1 = z := Option.some.inj hz
      subst z
      exact ⟨h.choose.2, h.choose_spec⟩
    next h => simp at hz
  · rintro ⟨h, hs⟩
    unfold scheduledEvent
    split
    next he =>
      have hz' : he.choose = ⟨z, h⟩ := slot.injective (he.choose_spec.trans hs.symm)
      exact congrArg some (congrArg Subtype.val hz')
    next he => exact (he ⟨⟨z, h⟩, hs⟩).elim

theorem scheduledEvent_valid (slot : ↑(strictEvents L D) ↪ Fin N)
    (s : Fin N) (z : StrictEvent L) (h : scheduledEvent slot s = some z) :
    z.edge ∈ D := by
  obtain ⟨hz, _⟩ := (scheduledEvent_eq_some_iff slot s z).mp h
  have hz' := hz
  change z ∈ univ.filter (fun e => e.edge ∈ D) at hz'
  exact (mem_filter.mp hz').2

theorem scheduledEvent_at (slot : ↑(strictEvents L D) ↪ Fin N)
    (z : ↑(strictEvents L D)) : scheduledEvent slot (slot z) = some z.1 :=
  (scheduledEvent_eq_some_iff slot (slot z) z.1).mpr ⟨z.2, rfl⟩

/-- Only one copy contains a specified event. -/
theorem scheduledEvent_card (slot : ↑(strictEvents L D) ↪ Fin N)
    (z : StrictEvent L) (hz : z ∈ strictEvents L D) :
    (univ.filter fun s => scheduledEvent slot s = some z).card = 1 := by
  classical
  have he : univ.filter (fun s => scheduledEvent slot s = some z) = {slot ⟨z, hz⟩} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hs
      obtain ⟨h, hh⟩ := (scheduledEvent_eq_some_iff slot s z).mp hs
      exact hh ▸ congrArg slot (Subtype.ext (by rfl))
    · rintro rfl
      exact scheduledEvent_at slot ⟨z, hz⟩
  rw [he, card_singleton]

#print axioms scheduledEvent_card

end

end RailBridge.Subdivision
