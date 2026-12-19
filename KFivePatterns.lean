import CutParityObstruction

/-!
# Three lists of internal multigraphs for a degree cut on five vertices

The four children have one edge each to the parent.
A sample selects a pair of sides, a boundary pattern and two independent bits.
For two odd parent edges, use a path with those ends.
For no odd parent edges, use a four-cycle.
For four odd parent edges, use the two pairs and a double edge between them.
-/

namespace CutParityLaw.KFive

open Finset

abbrev Sample := Fin 3 × Bool × Bool × Bool

/-- Side of the division of the four children into two pairs. -/
private def side (k : Fin 3) (x : Sample) (i : Fin 4) : Bool :=
  baseBit (if k = 0 then x.1.castSucc else if k = 1 then 1 else 0) i

/-- Name one child on each side by the value of this bit. -/
private def position (k : Fin 3) (x : Sample) (i : Fin 4) : Bool :=
  baseBit (if (k = 0 ∧ x.1 = 0) ∨ k = 2 then 1 else 0) i

/-- The first list uses all six pairs. Each other list favors one division. -/
def parent (k : Fin 3) (x : Sample) : Pattern :=
  (if k = 0 then x.1.castSucc else if x.1 = 2 then 3 else if k = 1 then 1 else 0,
    x.2.1)

/-- Internal multiplicities. The two last bits select the double edge. -/
def uses (k : Fin 3) (x : Sample) (i j : Fin 4) : ℕ :=
  if i = j then 0
  else if (parent k x).1 = 3 then
    if x.2.1 then
      if side k x i = side k x j then 1
      else
        let selected (v : Fin 4) := position k x v =
          if side k x v then x.2.2.1 else x.2.2.2
        if selected i ∧ selected j then 2 else 0
    else if side k x i = side k x j then 0 else 1
  else if side k x i = side k x j then
    if parity (parent k x) i then 0 else 1
  else if (position k x i ^^ position k x j) == x.2.2.1 then 1 else 0

/-- Slot i at child i is for the parent edge. The other slots are for child edges. -/
def child (p : Pattern) (m : Fin 4 → Fin 4 → ℕ) (i j : Fin 4) : Bool :=
  if i = j then parity p i else decide (m i j % 2 = 1)

theorem symmetric (k : Fin 3) (x : Sample) (i j : Fin 4) :
    uses k x i j = uses k x j i := by
  decide +revert

theorem no_loops (k : Fin 3) (x : Sample) (i : Fin 4) : uses k x i i = 0 := by
  simp [uses]

theorem at_most_two (k : Fin 3) (x : Sample) (i j : Fin 4) : uses k x i j ≤ 2 := by
  decide +revert

theorem two_odd (k : Fin 3) (x : Sample) (i : Fin 4) :
    (∑ j, (child (parent k x) (uses k x) i j).toNat) = 2 := by
  simp only [Fin.sum_univ_four]
  decide +revert

theorem connected (k : Fin 3) (x : Sample) (f : Fin 4 → Bool)
    (hn : ∃ i j, f i ≠ f j) :
    ∃ i j, 0 < uses k x i j ∧ f i ≠ f j := by
  have h : ∀ k x (a b c d : Bool), let g : Fin 4 → Bool := ![a,b,c,d]
      (∃ i j, g i ≠ g j) → ∃ i j, 0 < uses k x i j ∧ g i ≠ g j := by
    decide
  have hf : ![f 0,f 1,f 2,f 3] = f := by ext i; fin_cases i <;> rfl
  have hp := h k x (f 0) (f 1) (f 2) (f 3)
  dsimp only at hp
  rw [hf] at hp
  exact hp hn

#print axioms symmetric
#print axioms no_loops
#print axioms at_most_two
#print axioms two_odd
#print axioms connected

end CutParityLaw.KFive
