import SquareLegs

/-!
# Choice of square edges

A matched square uses its two cross edges. Each other square uses one cross edge.
The choice of internal edge gives the necessary parity at each port.
At a matched pair one end has a selected leg. A double edge can supply the other end.
-/

namespace RailBridge

open Finset

variable {I : Type} [DecidableEq I]

def crossBit (D : Finset I) (z : I × Bool → Bool) (s : Bool) (p : I × Bool) : Bool :=
  decide (p.1 ∈ D) || (z p ^^ s)

def rightDouble (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (D : Finset I) (p : I × Bool) : Bool :=
  decide ((sidePort R t p true).1.1 ∈ D)

def innerBit (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (D : Finset I)
    (q : I × Bool → Bool) (p : I × Bool) : Bool :=
  decide (p.1 ∉ D) && (q p == rightDouble R t D p)

/-- If a leg is missing, select one double edge for the pair. -/
def repairBit (R : Equiv.Perm (I × Bool)) (D : Finset I) (u : I × Bool → Bool) (y : I × Bool → Bool)
    (k : Bool) (p : I × Bool) : Bool :=
  if p.1 ∈ D then u p && !y (leg R (twin p) k)
  else !u (rootMark R D p) && !y p && (legIndex R D p != k)

def squareEdges [Fintype I] (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (y : I × Bool → Bool) (q : I × Bool → Bool) :
    Finset ((I × Bool) × Bool) :=
  univ.filter fun j =>
    let a := (squareSlots R t).symm j
    if a.2.1 then q (a.1, a.2.2) else y (a.1, a.2.2)

omit [DecidableEq I] in
@[simp] theorem mem_squareEdges [Fintype I] (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (y : I × Bool → Bool) (q : I × Bool → Bool) (p : I × Bool) (b : Bool) :
    sidePort R t p b ∈ squareEdges R t y q ↔ (if b then q p else y p) = true := by
  change squareSlots R t (p.1, b, p.2) ∈ _ ↔ _
  simp [squareEdges]

theorem crossBit_spec (D : Finset I) (z : I × Bool → Bool) (s : Bool)
    (hz : ∀ p : I × Bool, p.1 ∉ D → z p ≠ z (twin p)) (p : I × Bool) :
    if p.1 ∈ D then crossBit D z s p = true
    else crossBit D z s p ≠ crossBit D z s (twin p) := by
  by_cases hp : p.1 ∈ D
  · simp [hp, crossBit]
  · cases s <;> simp [crossBit, hp, hz p hp]

omit [DecidableEq I] in
theorem sidePort_edge (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (g : I × Bool → Bool) (p : I × Bool) :
    g (sidePort R t p false).1 = g (sidePort R t p true).1 ↔ g (R p) = g (R (R p)) := by
  cases h : t p <;> simp [sidePort, h, eq_comm]

theorem squareEdges_parity [Fintype I]
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (M : I → Bool)
    (D y q : I × Bool → Bool)
    (hy : ∀ p, y p = (!M p.1 && (q p == D (sidePort R t p true).1)))
    (hD : ∀ p : I × Bool, (if M p.1 then 1 else 0) +
      (if D (R p) then 1 else 0) + (if D (R (R p)) then 1 else 0) = (1 : ℕ))
    (hq : ∀ p : I × Bool, if M p.1 then q p = true else q p ≠ q (twin p)) (j : (I × Bool) × Bool) :
    (portDegree (squareCaps R t) (squareEdges R t y q) j : ZMod 2) =
      if D j.1 then 0 else 1 := by
  obtain ⟨p, b, rfl⟩ := sidePort_cases R t j
  have hl : (squareCaps R t).symm (sidePort R t p false) =
      sidePort R t (twin p) true := by
    apply (squareCaps R t).injective
    simp
  have hr : (squareCaps R t).symm (sidePort R t p true) = sidePort R t p false := by
    apply (squareCaps R t).injective
    simp
  have hd := hD p
  have h := hq p
  have he : (if M p.1 then 1 else 0) +
      (if D (sidePort R t p false).1 then 1 else 0) +
      (if D (sidePort R t p true).1 then 1 else 0) = (1 : ℕ) := by
    cases ht : t p <;> simp [sidePort, ht] <;> omega
  have h' := hq (twin p)
  rw [twin_fst] at h'
  have h₂ : (2 : ZMod 2) = 0 := by decide
  clear hq hD hd
  cases b <;> simp only [portDegree, hl, hr, mem_squareEdges, Bool.false_eq_true, if_false,
    if_true, hy]
  all_goals
    clear hl hr hy
    split_ifs at h h' he <;> first | omega | skip
  all_goals
    cases hx : q p <;> cases hy : q (twin p) <;> simp_all

#print axioms squareEdges_parity

end RailBridge
