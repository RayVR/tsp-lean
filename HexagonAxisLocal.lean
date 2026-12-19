import HexagonAxis
import HexagonPattern

/-!
# Local parity and connectivity for axis counts

Each corner of the six-cycle has an even degree.
When `a = false` and `dbl = true`, the h-slot equality gives a maximum of one zero edge on the six-cycle.
-/

namespace Hexagon

private def axisRing (h : Slot) (x y z a dbl : Bool) (c : Corner) : ℕ :=
  if c.2 then axisUnit h x y a c.1
  else if c.1 = h && !a && dbl then 1
  else axisHeavy h x y z a dbl c.1

private def missingCorner (h : Slot) (x y z a : Bool) : Corner :=
  if a then (h, false)
  else if x = y then (if x then (h + 2, false) else (h + 1, false))
  else if x then (h + 1, true)
  else if z then (h + 2, false)
  else (h + 1, false)

private lemma slot_cases (h i : Slot) : i = h ∨ i = h + 1 ∨ i = h + 2 := by
  fin_cases h <;> fin_cases i <;> decide

private lemma axisRing_pos (h : Slot) (x y z a dbl : Bool)
    (ha : a = true → choice x y z = true) (c : Corner)
    (hc : c ≠ missingCorner h x y z a) :
    0 < axisRing h x y z a dbl c := by
  rcases c with ⟨i, b⟩
  rcases slot_cases h i with hi | rfl | rfl
  · subst i
    have h1 : h ≠ h + 1 := by fin_cases h <;> decide
    cases b
    · cases a
      · cases dbl <;> simp [axisRing, axisHeavy]
      · exact False.elim (hc (by simp [missingCorner]))
    · simp [axisRing, axisUnit, h1]
  · have h1 : h + 1 ≠ h := by fin_cases h <;> decide
    have h2 : h + 1 ≠ h + 2 := by fin_cases h <;> decide
    cases b
    · cases a
      · cases x <;> cases y <;> cases z <;>
          simp [axisRing, axisHeavy, missingCorner, h1, h2] at hc ⊢
      · have hch := ha rfl
        cases x <;> cases y <;> cases z <;>
          simp [choice, axisRing, axisHeavy, h1] at hch ⊢
    · cases a <;> cases x <;> cases y <;>
        simp [axisRing, axisUnit, missingCorner, h1, h2] at hc ⊢
  · have h1 : h + 2 ≠ h := by fin_cases h <;> decide
    have h2 : h + 2 ≠ h + 1 := by fin_cases h <;> decide
    cases b
    · cases a
      · cases x <;> cases y <;> cases z <;>
          simp [axisRing, axisHeavy, missingCorner, h1, h2] at hc ⊢
      · have hch := ha rfl
        cases x <;> cases y <;> cases z <;>
          simp [choice, axisRing, axisHeavy, h1, h2] at hch ⊢
    · simp [axisRing, axisUnit, h2]

/-- Each corner has an even degree in the axis pattern with its light edges. -/
theorem axis_even (h : Slot) (r : Slot → Bool) (z a : Bool) (d : Slot → ℕ)
    (hd : d h = 0 ∨ d h = 2) (hs : ∀ i, i ≠ h → d i = 1)
    (ha : a = true → choice (r (h+1)) (r (h+2)) z = true)
    (i : Slot) (b : Bool) :
    Even (axisUnit h (r (h+1)) (r (h+2)) a (if b then i else i-1) +
      axisHeavy h (r (h+1)) (r (h+2)) z a (decide (d h = 2)) i +
      lightCount (d i) (r i) b) := by
  rw [Nat.even_iff]
  rcases slot_cases h i with hi | rfl | rfl
  · subst i
    have h1 : h ≠ h + 1 := by fin_cases h <;> decide
    have h2 : h - 1 ≠ h + 1 := by fin_cases h <;> decide
    rcases hd with hd | hd <;> rw [hd] <;>
      cases b <;> simp [axisUnit, axisHeavy, lightCount, h1, h2]
  · have h1 : h + 1 ≠ h := by fin_cases h <;> decide
    have h2 : h + 1 - 1 ≠ h + 1 := by fin_cases h <;> decide
    have hd1 : d (h + 1) = 1 := hs (h + 1) h1
    rw [hd1]
    revert ha
    generalize r (h + 1) = x
    generalize r (h + 2) = y
    intro ha
    cases a
    · cases b <;> cases x <;> cases y <;> cases z <;>
        simp [axisUnit, axisHeavy, lightCount, h1, h2]
    · have hch := ha rfl
      cases b <;> cases x <;> cases y <;> cases z <;>
        simp [choice, axisUnit, axisHeavy, lightCount, h1, h2] at hch ⊢
  · have h1 : h + 2 ≠ h := by fin_cases h <;> decide
    have h2 : h + 2 ≠ h + 1 := by fin_cases h <;> decide
    have h3 : h + 2 - 1 = h + 1 := by fin_cases h <;> decide
    have hd2 : d (h + 2) = 1 := hs (h + 2) h1
    rw [hd2]
    revert ha
    generalize r (h + 1) = x
    generalize r (h + 2) = y
    intro ha
    cases a
    · cases b <;> cases x <;> cases y <;> cases z <;>
        simp [axisUnit, axisHeavy, lightCount, h1, h2, h3]
    · have hch := ha rfl
      cases b <;> cases x <;> cases y <;> cases z <;>
        simp [choice, axisUnit, axisHeavy, lightCount, h1, h2, h3] at hch ⊢

/-- All corners have equal values if positive axis edges and the h-slot condition keep equal values. -/
theorem axis_connected (h : Slot) (x y z a dbl : Bool)
    (ha : a = true → choice x y z = true)
    (g : Corner → Bool)
    (hu : ∀ i, 0 < axisUnit h x y a i → g (i,true) = g (i+1,false))
    (hw : ∀ i, 0 < axisHeavy h x y z a dbl i → g (i,false) = g (i,true))
    (ht : a = false → dbl = true → g (h,false) = g (h,true)) :
    ∀ u v, g u = g v := by
  have hstep : ∀ c : Corner, 0 < axisRing h x y z a dbl c → g c = g (nextCorner c) := by
    rintro ⟨i, b⟩ hc
    cases b
    · by_cases hhd : i = h ∧ a = false ∧ dbl = true
      · rcases hhd with ⟨rfl, ha0, hdbl⟩
        simpa [nextCorner] using ht ha0 hdbl
      · have hcond : (decide (i = h) && !a && dbl) = false := by
          cases a <;> cases dbl <;> simp_all
        simp only [axisRing, hcond, Bool.false_eq_true, ↓reduceIte] at hc
        simpa [nextCorner] using hw i hc
    · simpa [axisRing, nextCorner] using hu i hc
  refine ring_constant _ ?_ g hstep
  intro i j hi hj
  have hm {k} (hk : axisRing h x y z a dbl k = 0) : k = missingCorner h x y z a :=
    Classical.byContradiction fun hne => (Nat.ne_of_gt (axisRing_pos h x y z a dbl ha k hne)) hk
  exact (hm hi).trans (hm hj).symm

#print axioms axis_even
#print axioms axis_connected

end Hexagon
