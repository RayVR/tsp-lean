import RationalSplitCover

/-!
# Schedules for strict rail improvements

An event omits one doubled step or changes one endpoint.
Only matched paths have events.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One local change to a walk defined by a perfect matching. -/
inductive StrictEvent (L : I → ℕ)
  | split (i : I) (s : Fin (L i))
  | detach (p : I × Bool)

instance (L : I → ℕ) : Fintype (StrictEvent L) :=
  Fintype.ofEquiv ((Σ i, Fin (L i)) ⊕ (I × Bool))
    { toFun := fun e => match e with
        | .inl e => .split e.1 e.2
        | .inr p => .detach p
      invFun := fun e => match e with
        | .split i s => .inl ⟨i, s⟩
        | .detach p => .inr p
      left_inv := by intro e; cases e <;> rfl
      right_inv := by intro e; cases e <;> rfl }

instance (L : I → ℕ) : DecidableEq (StrictEvent L) := Classical.decEq _

/-- The core edge changed by an event. -/
def StrictEvent.edge {L : I → ℕ} : StrictEvent L → I
  | .split i _ => i
  | .detach p => p.1

/-- Events available to one matching. -/
def strictEvents (L : I → ℕ) (D : Finset I) : Finset (StrictEvent L) :=
  univ.filter fun e => e.edge ∈ D

private def validEventEquiv (L : I → ℕ) (D : Finset I) :
    ↑(strictEvents L D) ≃ ((Σ i : ↑D, Fin (L i.1)) ⊕ (↑D × Bool)) where
  toFun e := by
    have he0 := e.2
    change e.1 ∈ univ.filter (fun z => z.edge ∈ D) at he0
    have he : e.1.edge ∈ D := (mem_filter.mp he0).2
    cases h : e.1 with
    | split i s => exact .inl ⟨⟨i, by simpa [StrictEvent.edge, h] using he⟩, s⟩
    | detach p => exact .inr (⟨p.1, by simpa [StrictEvent.edge, h] using he⟩, p.2)
  invFun e := by
    cases e with
    | inl e =>
        exact ⟨StrictEvent.split e.1.1 e.2, by
          simp [strictEvents, StrictEvent.edge, e.1.2]⟩
    | inr p =>
        exact ⟨StrictEvent.detach (p.1.1, p.2), by
          simp [strictEvents, StrictEvent.edge, p.1.2]⟩
  left_inv := by
    intro e
    apply Subtype.ext
    cases e with
    | mk e he => cases e <;> rfl
  right_inv := by
    intro e
    cases e with
    | inl e => cases e; rfl
    | inr e => cases e; rfl

/-- Each matched path has one event for each step and one for each end. -/
theorem strictEvents_card (L : I → ℕ) (D : Finset I) :
    (strictEvents L D).card = (∑ i ∈ D, L i) + 2 * D.card := by
  rw [← Fintype.card_coe, Fintype.card_congr (validEventEquiv L D)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  rw [sum_coe_sort]
  omega

/-- If the number of copies covers all events, each copy receives at most one event. -/
theorem exists_strict_event_schedule (L : I → ℕ) (D : Finset I) (N : ℕ)
    (hN : (∑ i ∈ D, L i) + 2 * D.card ≤ N) :
    Nonempty (↑(strictEvents L D) ↪ Fin N) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_coe, Fintype.card_fin, strictEvents_card] using hN

#print axioms strictEvents_card

end

end RailBridge.Subdivision
