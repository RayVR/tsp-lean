import Spine.Rows
import RegularMatching

/-!
# Slots on two sides of a tight cut

Each side has two ordered arms. The order starts at the cut.
For each block except the last in its arm, one slot leads to a later block on that arm.
At the last block the slots are its two ports.
-/

namespace Graft
open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [LinearOrder I]

structure Layout (I E : Type) [LinearOrder I] where
  side : I → Bool
  arm : I → Bool
  a : E → I × Bool
  b : E → I × Bool
  lt : ∀ e, (a e).1 < (b e).1
  full : ∀ s t, ∃ i, side i = s ∧ arm i = t

namespace Layout

variable (D : Layout I E)

def same (i j : I) : Prop := D.side i = D.side j ∧ D.arm i = D.arm j

def last (i : I) : Prop := ¬ ∃ j, D.same i j ∧ i < j

def port (p : I × Bool) (e : E) : Prop := D.a e = p ∨ D.b e = p

def inc (i : I) (e : E) : Prop := (D.a e).1 = i ∨ (D.b e).1 = i

def out (i : I) (e : E) : Prop := (D.a e).1 = i ∧ D.same i (D.b e).1

def slot (i : I) (c : Bool) (e : E) : Prop :=
  if D.last i then D.port (i,c) e else if c then D.out i e else D.inc i e ∧ ¬ D.out i e

def touches (s : Bool) (e : E) : Prop :=
  D.side (D.a e).1 = s ∨ D.side (D.b e).1 = s

def inside (s : Bool) (e : E) : Prop :=
  D.side (D.a e).1 = s ∧ D.side (D.b e).1 = s

def across (s t : Bool) (e : E) : Prop :=
  (D.side (D.a e).1 = s ∧ D.arm (D.a e).1 = t ∧ D.side (D.b e).1 ≠ s) ∨
  (D.side (D.b e).1 = s ∧ D.arm (D.b e).1 = t ∧ D.side (D.a e).1 ≠ s)

/-- One contact at each slot and one contact from each arm to the other side. -/
structure Pick (s : Bool) (X : Finset E) : Prop where
  valid : ∀ e ∈ X, D.touches s e
  one : ∀ i, D.side i = s → ∀ t, (X.filter (D.slot i t)).card = 1
  cross : ∀ t, (X.filter (D.across s t)).card = 1

/-- The counts before division by the common denominator. -/
structure Counts [Fintype E] (q : ℕ) : Prop where
  ports : ∀ p, (univ.filter (D.port p)).card = q
  later : ∀ i, ¬ D.last i → (univ.filter (D.out i)).card = q
  cross : ∀ s t, (univ.filter (D.across s t)).card = q

/-- The two port classes partition all incidences at a block. -/
theorem port_count (X : Finset E) (i : I) :
    (X.filter (D.inc i)).card =
      (X.filter (D.port (i,false))).card + (X.filter (D.port (i,true))).card := by
  classical
  have hu : X.filter (D.inc i) = X.filter (D.port (i,false)) ∪ X.filter (D.port (i,true)) := by
    ext e
    simp only [mem_filter, mem_union, port, inc, Prod.ext_iff]
    cases (D.a e).2 <;> cases (D.b e).2 <;> simp <;> tauto
  rw [hu,card_union_of_disjoint]
  rw [disjoint_left]
  intro e h₀ h₁
  have ht := D.lt e
  rcases (mem_filter.mp h₀).2 with a|a <;>
    rcases (mem_filter.mp h₁).2 with b|b <;> simp_all

end Layout

end
end Graft
