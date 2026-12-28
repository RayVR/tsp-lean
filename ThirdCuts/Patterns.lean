import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Nine rows on two triples of contacts

Each contact belongs to four rows. A state gives one triple for each child.
At the next division each child can exchange at most one of its contacts
with a contact from the common new triple. Both children use the same rows.
-/

namespace RailBridge.ThirdCuts

open Finset

abbrev Slot := Fin 3
abbrev Row := Fin 9
abbrev Mask := Row → Bool
abbrev Packet := Slot → Mask

/-- Three 12-bit fields each specify a subset of the nine rows. -/
def unpack (n : ℕ) : Packet := fun k r => n.testBit (12 * k.val + r.val)

private def codes : List (ℕ × ℕ) :=
  [(0x06305300f, 0x18613408d),
   (0x06305300f, 0x1a21580c5),
   (0x06305300f, 0x1a21510cc),
   (0x06305300f, 0x18a1640d1),
   (0x0e10d100f, 0x16210b056),
   (0x0e10d100f, 0x1a81450d2),
   (0x0e1099047, 0x14313204e),
   (0x0e1099047, 0x14912c05a),
   (0x0e1099047, 0x1941680c3),
   (0x0e1099047, 0x19414a0e1),
   (0x0e1099047, 0x19114c0e2),
   (0x1b014c0c3, 0x1a81540c3)]

/-- The twelve states, up to permutations of rows, children and contacts. -/
def frame (s : Fin 12) (d : Bool) : Packet :=
  let ab := codes.getD s.val (0,0)
  unpack (if d then ab.2 else ab.1)

/-- The new triple must meet every row. -/
def Covers (g : Packet) := ∀ r, ∃ k, g k r = true

def Four (w : Mask) := (∑ r, (w r).toNat) = 4

/-- The index 3 keeps the old triple intact. -/
def keep {α : Type} (a g : Slot → α) (i : Fin 4) (j : Slot) : Slot → α :=
  fun k => if k.val = i.val then g j else a k

def give {α : Type} (a g : Slot → α) (i : Fin 4) (j : Slot) : Slot → α :=
  fun k => if i.val < 3 ∧ k = j then a ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ else g k

/-- The second exchange uses either the first marked contact or a distinct one. -/
def other (i k : Fin 4) (d : Bool) : Slot :=
  if i.val < 3 ∧ k.val < 3 ∧ d then 1 else 0

/-- The row order is common to the two packets. Each side orders its own contacts. -/
def Fits (a b : Packet) : Prop :=
  ∃ (s : Fin 12) (d : Bool) (p q : Equiv.Perm Slot) (σ : Equiv.Perm Row),
    (∀ i r, a i r = frame s d (p i) (σ r)) ∧
    ∀ i r, b i r = frame s (!d) (q i) (σ r)

theorem frame_four (s : Fin 12) (d : Bool) (k : Slot) : Four (frame s d k) := by
  unfold Four
  simp only [Fin.sum_univ_succ]
  decide +revert

theorem frame_even (s : Fin 12) (r : Row) :
    ((∑ k, (frame s false k r).toNat) + ∑ k, (frame s true k r).toNat) % 2 = 0 := by
  simp only [Fin.sum_univ_three]
  decide +revert

theorem start_covers (r : Row) : ∃ k, frame 11 false k r = true := by
  decide +revert


end RailBridge.ThirdCuts
