import SquareChain
import SquarePorts

/-!
# Two choices on a chain of squares

At each unmatched end the cross edge meets the path that has two copies.
In the second square one bit exchanges the two cross labels.
If the matching contains the chain, the same bit selects one of two repairs.
-/

namespace RailBridge.Subdivision

open Finset

variable {B : Type} [DecidableEq B] {n : ℕ}
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool) (D : Finset (B ⊕ (B × Bool)))

def middleFlip {n : ℕ} (k : Fin n) (s : Bool) : Bool :=
  decide (k.val = 1) && s

def crossLabel (s : Bool) (p : (B × Fin n) × Bool) : B × Bool :=
  let z := (p.1.1, decide (p.1.2.val ≠ 0))
  let u := (p.2 ^^ z.2) ^^ middleFlip p.1.2 s
  if u ^^ t (chainEnd (Nat.le_of_succ_le hn) z) then R (R z) else R z

def matchedChain (b : B) := decide (Sum.inl b ∈ D)

def chainCross (s : Bool) (p : (B × Fin n) × Bool) : Bool :=
  decide (Sum.inr (crossLabel hn R t s p) ∉ D)

def extraLabel (s : Bool) (p : (B × Fin n) × Bool) : B × Bool :=
  if chainEnd (Nat.le_of_succ_le hn) (chainLabel p) = p then chainLabel p
  else
    let z := if p.2 then chainPerm (Nat.le_of_succ_le hn) R p else p
    crossLabel hn R t s (if t z == p.2 then twin z else z)

def chainDouble (s : Bool) (p : (B × Fin n) × Bool) : Bool :=
  decide (Sum.inr (extraLabel hn R t s p) ∈ D)

def chainRow (s : Bool) (p : (B × Fin n) × Bool) : Bool :=
  let a := chainPerm (Nat.le_of_succ_le hn) R
  !matchedChain D p.1.1 &&
    (chainCross hn R t D s p == chainDouble hn R t D s (sidePort a t p true).1)

def chainRepair (s : Bool) (p : (B × Fin n) × Bool) : Bool :=
  matchedChain D p.1.1 && p.2 && decide (p.1.2.val = s.toNat)

variable
    (hD : ∀ p : B × Bool,
      (if Sum.inl p.1 ∈ D then 1 else 0) + (if Sum.inr (R p) ∈ D then 1 else 0) +
        (if Sum.inr (R (R p)) ∈ D then 1 else 0) = (1 : ℕ))

include hD in
theorem chainCross_choice (s : Bool) (p : (B × Fin n) × Bool) :
    if matchedChain D p.1.1 then chainCross hn R t D s p = true
    else chainCross hn R t D s p ≠ chainCross hn R t D s (twin p) := by
  let z : B × Bool := (p.1.1, decide (p.1.2.val ≠ 0))
  have h := hD z
  have hc : (if Sum.inl p.1.1 ∈ D then 1 else 0) +
      (if Sum.inr (crossLabel hn R t s p) ∈ D then 1 else 0) +
      (if Sum.inr (crossLabel hn R t s (twin p)) ∈ D then 1 else 0) = (1 : ℕ) := by
    let u := (p.2 ^^ z.2) ^^ middleFlip p.1.2 s ^^ t (chainEnd (Nat.le_of_succ_le hn) z)
    have ha : crossLabel hn R t s p = if u then R (R z) else R z := rfl
    have hb : crossLabel hn R t s (twin p) = if !u then R (R z) else R z := by
      simp only [crossLabel, twin, u, z, Bool.not_xor]
    cases hu : u <;> simp only [ha, hb, hu, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    · exact h
    · exact (add_right_comm _ _ _).trans h
  unfold matchedChain chainCross
  split_ifs at hc <;> first | omega | simp_all

#print axioms chainCross_choice

end RailBridge.Subdivision
