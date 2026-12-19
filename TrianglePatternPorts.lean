import TrianglePatterns

/-!
# Port counts from a triangle pattern

On each active triangle, use the cap edges incident with even rails.
A triangle with three even rails uses all three cap edges if it is active.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {D F : Finset I} {A : Finset (I × Bool)}

/-- The rail count of a triangle pattern. -/
noncomputable def patternBase (D : Finset I) (A : Finset (I × Bool))
    (F : Finset I) (i : I) : ℕ :=
  if i ∉ D then 1
  else if i ∈ F ∨ (i, false) ∉ A ∨ (i, true) ∉ A then 2 else 0

/-- The cap count of a triangle pattern. -/
noncomputable def patternCap (R : Equiv.Perm (I × Bool))
    (D : Finset I) (A : Finset (I × Bool)) (p : I × Bool) : ℕ :=
  if p ∈ A ∧ (p.1 ∈ D ∨ (R p).1 ∈ D) then 1 else 0

omit [Fintype I] [DecidableEq I] in
private theorem symm_eq_square (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    R.symm p = R (R p) := by
  apply R.injective
  rw [R.apply_symm_apply, htri]

omit [Fintype I] in
/-- The two cap arcs incident with a port have the stated total. -/
theorem patternCap_pair (h : TrianglePattern R D A F)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    patternCap R D A p + patternCap R D A (R.symm p) =
      if p ∉ A then 0 else if p.1 ∈ D then 2 else 1 := by
  have hrA : R p ∈ A ↔ p ∈ A := h.rotate p
  have hsA : R (R p) ∈ A ↔ p ∈ A := (h.rotate (R p)).trans hrA
  have hh := h.hits p
  simp only [Hits] at hh
  rw [symm_eq_square htri]
  by_cases hpA : p ∈ A <;> by_cases h0 : p.1 ∈ D <;>
    by_cases h1 : (R p).1 ∈ D <;> by_cases h2 : (R (R p)).1 ∈ D <;>
    simp [patternCap, hpA, h0, h1, h2, hrA, hsA, htri] at hh ⊢

omit [Fintype I] in
/-- Each port has even degree in the pattern table. -/
theorem pattern_even (h : TrianglePattern R D A F)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    Even (patternBase D A F p.1 + patternCap R D A p +
      patternCap R D A (R.symm p)) := by
  rw [Nat.add_assoc, patternCap_pair h htri p]
  by_cases hpA : p ∈ A
  · by_cases hpD : p.1 ∈ D
    · simp only [hpA, not_true_eq_false, ↓reduceIte, hpD]
      simp only [patternBase, hpD, not_true_eq_false, ↓reduceIte]
      split <;> decide
    · have hf := h.odd p.1 hpD
      have hfalse : (p.1, false) ∈ A := hf.1
      have htrue : (p.1, true) ∈ A := hf.2
      simp [patternBase, hpD, hpA]
  · have hpD : p.1 ∈ D := by
      by_contra hnD
      have ha := h.odd p.1 hnD
      rcases p with ⟨i, b⟩
      cases b
      · exact hpA ha.1
      · exact hpA ha.2
    have hinactive : (p.1, false) ∉ A ∨ (p.1, true) ∉ A := by
      rcases p with ⟨i, b⟩
      cases b
      · exact Or.inl hpA
      · exact Or.inr hpA
    simp [patternBase, hpD, hpA, hinactive]

omit [Fintype I] in
private theorem active_rotor
    (h : TrianglePattern R D A F) (htri : ∀ p, R (R (R p)) = p)
    {g : I × Bool → Bool}
    (hc : ∀ p, 0 < patternCap R D A p → g p = g (R p))
    {p : I × Bool} (hp : p ∈ A) : g p = g (R p) := by
  have hrA : R p ∈ A := (h.rotate p).2 hp
  have hsA : R (R p) ∈ A := (h.rotate (R p)).2 hrA
  have hh := h.hits p
  simp only [Hits] at hh
  by_cases h0 : p.1 ∈ D
  · exact hc p (by simp [patternCap, hp, h0])
  by_cases h1 : (R p).1 ∈ D
  · exact hc p (by simp [patternCap, hp, h1])
  have h2 : (R (R p)).1 ∈ D := by
    by_contra h2
    simp [h0, h1, h2] at hh
  have a := hc (R p) (by simp [patternCap, hrA, h1, h2])
  have b := hc (R (R p)) (by simp [patternCap, hsA, h2])
  rw [htri] at b
  exact b.symm.trans a.symm

omit [Fintype I] in
private theorem active_twin (h : TrianglePattern R D A F) {p : I × Bool}
    (hp : p ∉ A) : twin p ∈ A := by
  have hc := h.cover p.1
  rcases p with ⟨i, b⟩
  cases b <;> simp [twin] at hp ⊢ <;> tauto

omit [Fintype I] in
/-- Positive rail and cap counts connect all ports. -/
theorem pattern_connected (h : TrianglePattern R D A F)
    (htri : ∀ p, R (R (R p)) = p)
    (g : I × Bool → Bool)
    (hr : ∀ i, 0 < patternBase D A F i → g (i, false) = g (i, true))
    (hc : ∀ p, 0 < patternCap R D A p → g p = g (R p)) :
    ∀ p q, g p = g q := by
  let f : I × Bool → Bool := fun p => if p ∈ A then g p else false
  have hfCap : ∀ p, f p = f (R p) := by
    intro p
    by_cases hp : p ∈ A
    · have hRp : R p ∈ A := (h.rotate p).2 hp
      simp only [f, hp, hRp, if_true]
      exact active_rotor h htri hc hp
    · have hRp : R p ∉ A := by simpa [h.rotate p] using hp
      simp [f, hp, hRp]
  have hfRail : ∀ i, i ∉ D ∨ i ∈ F → f (i, false) = f (i, true) := by
    intro i hi
    rcases hi with hi | hi
    · have ha := h.odd i hi
      simp only [f, ha.1, ha.2, if_true]
      exact hr i (by simp [patternBase, hi])
    · have ha := h.full i hi
      simp only [f, ha.2.1, ha.2.2, if_true]
      exact hr i (by simp [patternBase, ha.1, hi])
  have hf : ∀ p ∈ A, ∀ q ∈ A, f p = f q := h.connected f hfCap hfRail
  have hto (p : I × Bool) : g p = f (if p ∈ A then p else twin p) := by
    by_cases hp : p ∈ A
    · simp [f, hp]
    · have htA := active_twin h hp
      have hbase : 0 < patternBase D A F p.1 := by
        have hpD : p.1 ∈ D := by
          by_contra hpD
          have ha := h.odd p.1 hpD
          rcases p with ⟨i, b⟩
          cases b <;> simp_all
        have hinactive : (p.1, false) ∉ A ∨ (p.1, true) ∉ A := by
          rcases p with ⟨i, b⟩
          cases b
          · exact Or.inl hp
          · exact Or.inr hp
        simp [patternBase, hpD, hinactive]
      have he := hr p.1 hbase
      rcases p with ⟨i, b⟩
      cases b
      · have ht : (i, true) ∈ A := by simpa [twin] using htA
        simp only [hp, if_false]
        change g (i, false) = f (i, true)
        rw [show f (i, true) = g (i, true) by simp [f, ht]]
        exact he
      · have ht : (i, false) ∈ A := by simpa [twin] using htA
        simp only [hp, if_false]
        change g (i, true) = f (i, false)
        rw [show f (i, false) = g (i, false) by simp [f, ht]]
        exact he.symm
  intro p q
  have hpA : (if p ∈ A then p else twin p) ∈ A := by
    split
    next hp => exact hp
    next hp => exact active_twin h hp
  have hqA : (if q ∈ A then q else twin q) ∈ A := by
    split
    next hq => exact hq
    next hq => exact active_twin h hq
  exact (hto p).trans ((hf _ hpA _ hqA).trans (hto q).symm)

#print axioms patternCap_pair
#print axioms pattern_even
#print axioms pattern_connected

end

end RailBridge.Subdivision
