import Hexagon

/-!
# Connectivity and parity on a six-cycle

The base has five or six edges. Its odd vertices are the selected ends of the single edges.
-/

namespace Hexagon

open Finset

private def ringCount (p q : Option Slot) (r : Slot → Bool) (e : Corner) : ℕ :=
  if e.2 then unitCount p q r e.1 else baseCount p q r e.1

def nextCorner (c : Corner) : Corner :=
  if c.2 then (c.1 + 1, false) else (c.1, true)

private lemma ring_at_most_one_zero (p q : Option Slot) (r : Slot → Bool)
    {e₁ e₂ : Corner} (h₁ : ringCount p q r e₁ = 0) (h₂ : ringCount p q r e₂ = 0) :
    e₁ = e₂ := by
  rcases e₁ with ⟨i₁, b₁⟩
  rcases e₂ with ⟨i₂, b₂⟩
  cases p with
  | none =>
      cases q with
      | none =>
          cases b₁ <;> simp [ringCount, unitCount, baseCount] at h₁
      | some j =>
          cases b₁ <;> cases b₂ <;> simp [ringCount, unitCount, baseCount] at h₁ h₂
          subst h₁
          subst h₂
          rfl
  | some s =>
      simp only [ringCount, unitCount, baseCount] at h₁ h₂
      generalize r s = a at h₁ h₂
      generalize r (s + 1) = c at h₁ h₂
      cases a <;> cases c <;> cases b₁ <;> cases b₂ <;> simp at h₁ h₂
      all_goals
        try split_ifs at h₁ h₂
        all_goals simp_all

/-- A missing side of a six-cycle does not disconnect its corners. -/
theorem ring_constant (d : Corner → ℕ)
    (hz : ∀ {i j}, d i = 0 → d j = 0 → i = j)
    (g : Corner → Bool) (hstep : ∀ c : Corner, 0 < d c → g c = g (nextCorner c)) :
    ∀ a b, g a = g b := by
  have hnext : ∀ c : Corner, g c = g (nextCorner c) := by
    intro c
    by_cases hpos : 0 < d c
    · exact hstep c hpos
    · have hc0 : d c = 0 := Nat.eq_zero_of_not_pos hpos
      have hother : ∀ e : Corner, e ≠ c → g e = g (nextCorner e) := by
        intro e he
        apply hstep e
        exact Nat.pos_of_ne_zero fun he0 => he (hz he0 hc0)
      rcases c with ⟨i, b⟩
      have h1 : i + 1 ≠ i := by fin_cases i <;> decide
      have h2 : i + 2 ≠ i := by fin_cases i <;> decide
      have h3 : i + 2 + 1 = i := by fin_cases i <;> decide
      cases b
      · have e1 : g (i, true) = g (i + 1, false) := hother (i, true) (by simp)
        have e2 : g (i + 1, false) = g (i + 1, true) := hother (i + 1, false) (by simp [h1])
        have e3 : g (i + 1, true) = g (i + 2, false) := by
          simpa [nextCorner, add_assoc] using hother (i + 1, true) (by simp)
        have e4 : g (i + 2, false) = g (i + 2, true) := hother (i + 2, false) (by simp [h2])
        have e5 : g (i + 2, true) = g (i, false) := by
          simpa [nextCorner, h3] using hother (i + 2, true) (by simp)
        simpa [nextCorner] using (e1.trans (e2.trans (e3.trans (e4.trans e5)))).symm
      · have e1 : g (i + 1, false) = g (i + 1, true) := hother (i + 1, false) (by simp)
        have e2 : g (i + 1, true) = g (i + 2, false) := by
          simpa [nextCorner, add_assoc] using hother (i + 1, true) (by simp [h1])
        have e3 : g (i + 2, false) = g (i + 2, true) := hother (i + 2, false) (by simp)
        have e4 : g (i + 2, true) = g (i, false) := by
          simpa [nextCorner, h3] using hother (i + 2, true) (by simp [h2])
        have e5 : g (i, false) = g (i, true) := hother (i, false) (by simp)
        simpa [nextCorner] using (e1.trans (e2.trans (e3.trans (e4.trans e5)))).symm
  have hall : ∀ c : Corner, g c = g (0, false) := by
    have h01 : g (0, false) = g (0, true) := hnext (0, false)
    have h12 : g (0, true) = g (1, false) := hnext (0, true)
    have h23 : g (1, false) = g (1, true) := hnext (1, false)
    have h34 : g (1, true) = g (2, false) := hnext (1, true)
    have h45 : g (2, false) = g (2, true) := hnext (2, false)
    rintro ⟨i, b⟩
    fin_cases i <;> cases b
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact (h01.trans (h12.trans h23)).symm
    · exact (h01.trans (h12.trans (h23.trans h34))).symm
    · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
  intro a b
  rw [hall a, hall b]

/-- All corners of a hexagon have equal values if positive ring edges keep equal values. -/
theorem base_connected (p q : Option Slot) (r : Slot → Bool) (g : Corner → Bool)
    (hm : ∀ i : Slot, 0 < unitCount p q r i → g (i,true) = g (i+1,false))
    (hh : ∀ i : Slot, 0 < baseCount p q r i → g (i,false) = g (i,true)) :
    ∀ a b, g a = g b := by
  have hstep : ∀ c : Corner, 0 < ringCount p q r c → g c = g (nextCorner c) := by
    rintro ⟨i, b⟩ hc
    cases b
    · simpa [ringCount, nextCorner] using hh i hc
    · simpa [ringCount, nextCorner] using hm i hc
  exact ring_constant _ (ring_at_most_one_zero p q r) g hstep

theorem pair_spec (d : Slot → ℕ) (hd : ∀ i, d i ≤ 2) (he : Even (∑ i, d i)) :
    (pair d = none → ∀ i, d i ≠ 1) ∧
    (∀ s, pair d = some s → ∀ i, d i = 1 ↔ i = s ∨ i = s + 1) := by
  rw [Fin.sum_univ_three] at he
  rcases he with ⟨k, hk⟩
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  unfold pair
  split_ifs with h01 h12 h20
  · refine ⟨by simp, fun s hs i => ?_⟩
    cases hs
    fin_cases i <;> simp <;> omega
  · refine ⟨by simp, fun s hs i => ?_⟩
    cases hs
    fin_cases i <;> simp <;> omega
  · refine ⟨by simp, fun s hs i => ?_⟩
    cases hs
    fin_cases i <;> simp <;> omega
  · refine ⟨fun _ i => ?_, by simp⟩
    simp only [not_and_or] at h01 h12 h20
    fin_cases i <;> dsimp <;> omega

/-- Each corner has even degree in the base hexagon pattern with single light edges. -/
theorem base_even (d : Slot → ℕ) (hd : ∀ i, d i ≤ 2) (he : Even (∑ i, d i))
    (q : Option Slot) (r : Slot → Bool) (i : Slot) (b : Bool) :
    Even (unitCount (pair d) q r (if b then i else i-1) + baseCount (pair d) q r i +
      (if d i = 1 ∧ b = r i then 1 else 0)) := by
  have ⟨hnone, hsome⟩ := pair_spec d hd he
  cases hp : pair d with
  | none =>
      have hdi : d i ≠ 1 := hnone hp i
      rw [Nat.even_iff]
      simp only [unitCount, baseCount, hdi, false_and, ↓reduceIte, add_zero]
      cases q with
      | none => simp
      | some j =>
          by_cases hj : some j = some i <;> simp [hj]
  | some s =>
      have hdi : d i = 1 ↔ i = s ∨ i = s + 1 := hsome s hp i
      rw [Nat.even_iff]
      simp only [hdi, unitCount, baseCount]
      have hi : i = s ∨ i = s + 1 ∨ i = s + 2 := by
        fin_cases s <;> fin_cases i <;> decide
      rcases hi with hi | hi | hi
      · rw [hi]
        have h1 : s - 1 ≠ s := by fin_cases s <;> decide
        have h2 : s ≠ s + 2 := by fin_cases s <;> decide
        generalize r s = a
        generalize r (s + 1) = c
        cases a <;> cases c <;> cases b <;> simp [h1, h2]
      · rw [hi]
        have h1 : s + 1 ≠ s := by fin_cases s <;> decide
        have h2 : s + 1 - 1 = s := by fin_cases s <;> decide
        have h3 : s + 1 ≠ s + 2 := by fin_cases s <;> decide
        generalize r s = a
        generalize r (s + 1) = c
        cases a <;> cases c <;> cases b <;> simp [h1, h2, h3]
      · rw [hi]
        have h1 : s + 2 ≠ s := by fin_cases s <;> decide
        have h2 : s + 2 ≠ s + 1 := by fin_cases s <;> decide
        have h3 : s + 2 - 1 ≠ s := by fin_cases s <;> decide
        generalize r s = a
        generalize r (s + 1) = c
        cases a <;> cases c <;> cases b <;> simp [h1, h2, h3]

#print axioms base_connected
#print axioms base_even

end Hexagon
