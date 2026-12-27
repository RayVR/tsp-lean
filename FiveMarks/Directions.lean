import FiveMarks.Cube
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Five marks in three coordinates

Two marked differences in each of the first two coordinates and
one in the third determine all fifteen differences. Sixteen bits
specify the other ten linear functions.
-/

namespace RailBridge.FiveMarks
open Finset

abbrev Vector := Fin 3 → Bool
abbrev Word := Fin 5 → Fin 3
abbrev Input := Fin 16 → Bool

def dot (u v : Vector) :=
  (u 0 && v 0) ^^ (u 1 && v 1) ^^ (u 2 && v 2)

def basis (T : Fin 3 → Vector) : Prop :=
  (∀ x : Vector, (∀ i, dot (T i) x = false) → ∀ j, x j = false) ∧
  ∀ i, ∃ x : Vector, ∀ j, dot (T j) x = decide (j = i)

def initial : Word := ![0,0,1,1,2]

/-- The first two coordinates each take six coefficients.
The third takes four. The five entries on the initial colors are fixed. -/
def forms {α : Type} (add mul : α → α → α) (z : Fin 16 → α)
    (x : Fin 5 → α) (i : Fin 5) : Fin 3 → α :=
  let p (j l) := add (mul (z j) (x 0)) (mul (z l) (x 1))
  let q (j l) := add (mul (z j) (x 2)) (mul (z l) (x 3))
  let r (j) := mul (z j) (x 4)
  ![![x 0,x 1,p 0 1,p 2 3,p 4 5] i,
    ![q 6 7,q 8 9,x 2,x 3,q 10 11] i,
    ![r 12,r 13,r 14,r 15,x 4] i]

def detects (z : Input) (w : Word) (T : Fin 3 → Vector) : Prop :=
  ∀ x : Fin 5 → Bool, (∀ i, dot (T (w i)) (forms Bool.xor Bool.and z x i) = false) →
    ∀ i, x i = false

private def unpack (a : ℕ) : Vector := fun i => a.testBit i.val

def directions (a b c : ℕ) : Fin 3 → Vector := ![unpack a,unpack b,unpack c]

def bases := [directions 3 5 2, directions 3 6 1, directions 5 3 2,
  directions 6 3 1, directions 7 3 2, directions 7 3 6]

theorem valid_basis (T) (h : T ∈ bases) : basis T := by
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold basis <;> decide +kernel

private def test (s : ℕ) (u : Vector) (i : Fin 5) : ℕ :=
  let x := fun j : Fin 5 => if s.testBit j.val then full 16 else 0
  let y := forms (· ^^^ ·) (· &&& ·) (fun j => column 16 j.val) x i
  (if u 0 then y 0 else 0) ^^^ (if u 1 then y 1 else 0) ^^^ (if u 2 then y 2 else 0)

theorem full_on {n j : ℕ} (hj : j < 2^n) : (full n).testBit j = true := by
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

private theorem test_eq (z : Input) {j : ℕ} (hj : j < 2^16)
    (hz : ∀ i, (column 16 i.val).testBit j = z i)
    (x : Fin 5 → Bool) (s : ℕ) (hs : ∀ i, s.testBit i.val = x i)
    (u : Vector) (i : Fin 5) :
    (test s u i).testBit j = dot u (forms Bool.xor Bool.and z x i) := by
  have ht (b : Bool) (m : ℕ) : (if b then m else 0).testBit j = (b && m.testBit j) := by
    cases b <;> simp
  have hf : (full 16).testBit j = true := full_on hj
  have read (P : Fin 16 → ℕ) (X : Fin 5 → ℕ) (hP : ∀ a, (P a).testBit j = z a)
      (hX : ∀ a, (X a).testBit j = x a) (k : Fin 3) :
      (forms (· ^^^ ·) (· &&& ·) P X i k).testBit j =
        forms Bool.xor Bool.and z x i k := by
    fin_cases i <;> fin_cases k <;> simp [forms,Nat.testBit_xor,Nat.testBit_and,hP,hX]
  have hx (a : Fin 5) : (if s.testBit a.val then full 16 else 0).testBit j = x a := by
    rw [ht,hf,Bool.and_true,hs]
  have hh := read (fun i => column 16 i.val) (fun a => if s.testBit a.val then full 16 else 0) hz hx
  simp only [test,dot,Nat.testBit_xor,ht,hh]

def passes (B : List (Fin 3 → Vector)) (w : Word) : ℕ :=
  anyBit B fun T => allBits 16 (List.range 32).tail fun s =>
    anyBit (List.finRange 5) fun i => test s (T (w i)) i

theorem passes_sound {B : List (Fin 3 → Vector)} (hv : ∀ T ∈ B, basis T)
    (z : Input) {j : ℕ} (hj : j < 2^16)
    (hz : ∀ i, (column 16 i.val).testBit j = z i)
    {w : Word} (h : (passes B w).testBit j = true) :
    ∃ T, basis T ∧ detects z w T := by
  obtain ⟨T,hT,h⟩ := (anyBit_iff _ _ _).mp h
  refine ⟨T,hv T hT,?_⟩
  intro x hx i
  by_contra hn
  have aux : ∀ x : Fin 5 → Bool, ∀ i, x i ≠ false →
      ∃ s ∈ (List.range 32).tail, ∀ i : Fin 5, s.testBit i.val = x i := by decide +kernel
  obtain ⟨s,hs,ht⟩ := aux x i hn
  obtain ⟨r,_,hr⟩ := (anyBit_iff _ _ _).mp ((allBits_iff _ _ hj).mp h _ hs)
  rw [test_eq z hj hz x s ht,hx] at hr
  contradiction

#print axioms passes_sound

end RailBridge.FiveMarks
