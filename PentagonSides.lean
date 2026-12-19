import PairInsertion

/-!
# Three internal walks on two pentagons

Each bit of a natural number gives one of the five sides in cyclic order.
The two sets of sides and the four internal rails give the walk.
-/

namespace ChordLift

noncomputable section

/-- The two half cycles have an arbitrary matching between them. -/
def pentagonPair (p : Fin 5 → Fin 5) (i j : Bool × Fin 5) : ℝ :=
  if i.1 = j.1 then
    let q := if i.1 then p else id
    if q i.2 + 1 = q j.2 ∨ q j.2 + 1 = q i.2 then 1/2 else 0
  else if i.2 = j.2 then 1 else 0

theorem pentagon_pair_root (p : Fin 5 → Fin 5) :
    pentagonPair p (false, 0) (true, 0) = 1 := by
  simp [pentagonPair]

end
end ChordLift

namespace ChordLift.Pentagon

open Finset

/-- The bit at position `i` gives the count from `i` to `i+1` in each direction. -/
def side (m : ℕ) (i j : Fin 5) : ℕ :=
  if (i + 1 = j ∧ m.testBit i.val) ∨ (j + 1 = i ∧ m.testBit j.val) then 1 else 0

/-- Each index gives a different pair of side sets. -/
def three (x y z : ℕ) (s : Fin 3) : ℕ := if s = 0 then x else if s = 1 then y else z

def left (d : Bool) := three 11 22 (if d then 29 else 13)

/-- Label zero has two links to the initial vertices and no internal rail. -/
def rail (d : Bool) (s : Fin 3) (i : Fin 5) : ℕ :=
  if i = 0 then 0 else if i.val = s.val + 1 ∨ (i = 4 ∧ d ∧ s = 2) then 2 else 1

def attachment (d : Bool) (s : Fin 3) (i : Fin 5) : ℕ :=
  if i = 0 then (if d ∧ s = 2 then 0 else 1) else 0

/-- The first pentagon has two parts in the first two states and in the third state of mode `false`. -/
def splitAt (s : Fin 3) : Fin 5 := if s = 0 then 2 else if s = 1 then 3 else 1

def internal (p : Fin 5 → Fin 5) (r : Bool → Fin 3 → ℕ)
    (d : Bool) (s : Fin 3) (i j : Bool × Fin 5) : ℕ :=
  if i.1 = j.1 then
    if i.1 then side (r d s) (p i.2) (p j.2) else side (left d s) i.2 j.2
  else if i.2 = j.2 then rail d s i.2 else 0

def sides_ok (p : Fin 5 → Fin 5) (d : Bool) (m : Fin 3 → ℕ) : Prop :=
  (∀ s i, ((∑ j : Fin 5, side (m s) (p i) (p j)) + rail d s i + attachment d s i) % 2 = 0) ∧
  ∀ i : Fin 5, (∑ s : Fin 3, side (m s) i (i+1)) ≤ 2

def joins (p : Fin 5 → Fin 5) (d : Bool) (m : Fin 3 → ℕ) : Prop :=
  (∀ s, ∃ i, i ≠ 0 ∧ 0 < side (m s) (p 0) (p i)) ∧
  (∀ s, (d = true ∧ s = 2) ∨ ∃ i j,
    i ≠ 0 ∧ i ≤ splitAt s ∧ splitAt s < j ∧ 0 < side (m s) (p i) (p j))

instance (p : Fin 5 → Fin 5) (d : Bool) (m : Fin 3 → ℕ) : Decidable (sides_ok p d m) := by
  unfold sides_ok
  infer_instance

instance (p : Fin 5 → Fin 5) (d : Bool) (m : Fin 3 → ℕ) : Decidable (joins p d m) := by
  unfold joins
  infer_instance

theorem left_ok (d : Bool) : sides_ok id d (left d) := by
  cases d <;> decide +kernel

theorem rail_ok : (∀ d s i, (i : Fin 5) ≠ 0 → 0 < rail d s i) ∧
    (∀ d i, (∑ s : Fin 3, rail d s i) ≤ 4) := by decide +kernel

#print axioms left_ok
#print axioms rail_ok

private theorem left_parts (d : Bool) (s : Fin 3) (g : Fin 5 → Bool)
    (he : ∀ i j, 0 < side (left d s) i j → g i = g j) :
    (∀ i : Fin 5, i ≠ 0 → g i = if i ≤ splitAt s then g 1 else g 4) ∧
    (d = true ∧ s = 2 → g 1 = g 4) ∧ (g 1 = g 4 → g 0 = g 1) := by
  have ha : s ≠ 1 → g 0 = g 1 := by
    intro hs
    apply he
    revert hs
    cases d <;> fin_cases s <;> decide
  have hb : s ≠ 2 → g 1 = g 2 := by
    intro hs
    apply he
    revert hs
    cases d <;> fin_cases s <;> decide
  have hc : s ≠ 0 → g 2 = g 3 := by
    intro hs
    apply he
    revert hs
    cases d <;> fin_cases s <;> decide
  have hd : s ≠ 1 → g 3 = g 4 := by
    intro hs
    apply he
    revert hs
    cases d <;> fin_cases s <;> decide
  have hf : (s = 1 ∨ (d = true ∧ s = 2)) → g 4 = g 0 := by
    intro hs
    apply he
    revert hs
    cases d <;> fin_cases s <;> decide
  refine ⟨?_,?_,?_⟩
  · intro i hi
    fin_cases s <;> fin_cases i <;> simp_all [splitAt]
  · rintro ⟨hd,hs⟩
    exact (ha (by omega)).symm.trans (hf (.inr ⟨hd, hs⟩)).symm
  · intro h
    by_cases hs : s = 1
    · exact (hf (.inl hs)).symm.trans h.symm
    exact ha hs

theorem connected {p : Fin 5 → Fin 5} {r : Bool → Fin 3 → ℕ} {d : Bool}
    (hr : joins p d (r d)) (s : Fin 3) (g : Bool × Fin 5 → Bool)
    (he : ∀ i j, 0 < internal p r d s i j → g i = g j) (i j) : g i = g j := by
  have hl (i j) (h : 0 < side (left d s) i j) : g (false,i) = g (false,j) := he _ _ (by
    simpa [internal] using h)
  have hri (i j) (h : 0 < side (r d s) (p i) (p j)) : g (true,i) = g (true,j) := he _ _ (by
    simpa [internal] using h)
  have hh (i) (hi : i ≠ 0) : g (false,i) = g (true,i) := he _ _ (by
    simpa [internal] using rail_ok.1 d s i hi)
  obtain ⟨h1,h2,h3⟩ := left_parts d s (fun i => g (false,i)) hl
  have h14 : g (false,1) = g (false,4) := by
    rcases hr.2 s with h | ⟨u,v,hu,hu',hv,h⟩
    · exact h2 h
    have hv' : v ≠ 0 := by omega
    have h4 := (hh u hu).trans ((hri u v h).trans (hh v hv').symm)
    simpa only [h1 u hu, h1 v hv', if_pos hu', if_neg (not_le.mpr hv)] using h4
  have hf (i : Fin 5) : g (false,i) = g (false,1) := by
    by_cases hi : i = 0
    · subst i; exact h3 h14
    exact (h1 i hi).trans (by simp [h14])
  have hall (z : Bool × Fin 5) : g z = g (false,1) := by
    rcases z with ⟨_|_,a⟩
    · exact hf a
    by_cases ha : a = 0
    · subst a
      obtain ⟨b,hb,hb'⟩ := hr.1 s
      exact (hri 0 b hb').trans ((hh b hb).symm.trans (hf b))
    exact (hh a ha).symm.trans (hf a)
  exact (hall i).trans (hall j).symm

#print axioms connected

end ChordLift.Pentagon
