import SquarePorts

/-!
# Two terminal labels for each chain

The smaller terminal specifies an edge. A Boolean coordinate distinguishes its two ends.
-/

namespace RailBridge

open Finset

theorem label_terminals {X : Type} [Fintype X] (T P f U : X → X)
    (hf : ∀ p, P (f p) = f p) (hf₀ : ∀ p, P p = p → f p = p)
    (hu : ∀ p, P p = p → P (U p) = U p)
    (hu₂ : ∀ p, P p = p → U (U p) = p) (hne : ∀ p, P p = p → U p ≠ p)
    (ht : ∀ p, f (T p) = U (f p)) (hp : ∀ p, P p ≠ p → f (P p) = U (f p)) :
    ∃ (B : Type) (_ : Fintype B) (j : X → B × Bool) (i : B × Bool → X),
      (∀ p, j (T p) = twin (j p)) ∧
      (∀ p, P p ≠ p → j (P p) = twin (j p)) ∧
      (∀ p, P (i p) = i p) ∧
      (∀ p, j (i p) = p) ∧ (∀ p, P p = p → i (j p) = p) := by
  classical
  letI : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let B := {p : X // P p = p ∧ p < U p}
  let j (p : X) : B × Bool :=
    if h : f p < U (f p) then (⟨_, hf p, h⟩, false)
    else (⟨U (f p), hu _ (hf p), by
      rw [hu₂ _ (hf p)]
      exact lt_of_le_of_ne (not_lt.mp h) (hne _ (hf p))⟩, true)
  let i := fun p : B × Bool => if p.2 then U p.1.val else p.1.val
  have hj (p q : X) (h : f q = U (f p)) : j q = twin (j p) := by
    have h₂ := hu₂ _ (hf p)
    rcases lt_or_gt_of_ne (hne _ (hf p)) with hl | hl
    · simp [j, hl, not_lt.mpr hl.le, twin, h, h₂]
    · simp [j, hl, not_lt.mpr hl.le, twin, h, h₂]
  refine ⟨B, inferInstance, j, i, fun p => hj _ _ (ht p), fun p h => hj _ _ (hp p h), ?_, ?_, ?_⟩
  · rintro ⟨p, _ | _⟩
    · exact p.property.1
    · exact hu _ p.property.1
  · rintro ⟨⟨p,h₀,h₁⟩, _ | _⟩
    · simp [i, j, hf₀ p h₀, h₁]
    · simp [i, j, hf₀ _ (hu _ h₀), hu₂ _ h₀, not_lt.mpr h₁.le]
  · intro p h
    dsimp [j]
    split <;> simp [i, hf₀ p h, hu₂ p h]

#print axioms label_terminals

/-- A component of pairs without a terminal would give a cut of size zero. -/
theorem pair_reach {V : Type} [Fintype V] [DecidableEq V]
    (a : Equiv.Perm (V × Bool))
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (ht : ∃ p, a (a p) ≠ p)
    (g : V × Bool → Bool)
    (he : ∀ p, g (twin p) = g p)
    (hd : ∀ p, g (if a (a p) = p then a p else p) = g p)
    (hi : ∀ p, (if a (a p) = p then a p else p) = p → g p = true) :
    ∀ p, g p = true := by
  let f := fun v => g (v, false)
  have hf (p : V × Bool) : f p.1 = g p := by
    obtain ⟨v, _ | _⟩ := p
    · rfl
    · exact he (v,true)
  have hsame (p) : f p.1 = f (a p).1 := by
    rw [hf, hf]
    by_cases h : a (a p) = p
    · simpa [h] using (hd p).symm
    · have h' : a (a (a p)) ≠ a p := fun e => h (a.injective e)
      rw [hi p (by simp [h]), hi _ (by simp [h'])]
  obtain ⟨z, hz⟩ := ht
  intro p
  by_contra hn
  have hc := h4 f ⟨p.1, z.1, by rwa [hf, hf, hi z (by simp [hz])]⟩
  rw [filter_eq_empty_iff.mpr (fun p _ h => h (hsame p)), card_empty] at hc
  omega

#print axioms pair_reach

end RailBridge
