import PathLaws
import SixTreeExchange

/-!
# An oriented boundary law for six trees

Write P for a pair and F for an even set on the four ports.
The rows use P and its complement, two copies of F, and
the symmetric difference of P and F with its complement.
This preserves a specified orientation of the repeated pattern.
-/

namespace CutParityLaw.Six

open Finset PathPair
noncomputable section
local notation "𝔽" => ZMod 2

/-- Each row has an even pattern, including the two equal rows. -/
theorem patterns (p : Pattern) (f : Fin 4 → Bool) (hf : (∑ j, bit (f j)) = 0) :
    ∃ r : Row → Pattern, ∀ x j, parity (r x) j = mask (parity p j) (f j) x := by
  obtain ⟨q,rfl⟩ := even_pattern f hf
  have h : ∀ p q : Pattern, ∀ x : Row,
      (∑ j, bit (mask (parity p j) (parity q j) x)) = 0 := by
    simp only [Fin.sum_univ_four]
    decide
  choose r hr using fun x => even_pattern _ (h p q x)
  exact ⟨r,fun x => congrFun (hr x)⟩

/-- On the four other rows, the two free coordinates select the
symmetric difference and the complement. -/
private def shift (a b : Bool) (x : Row) : Row :=
  if x.1 ≠ 0 ∧ x.2 = false then (if (decide (x.1 = 2) ^^ b) then 2 else 1,false) else
    let s := decide (x.1 ≠ 0) ^^ a
    let t := (if x.1 = 0 then x.2 else decide (x.1 = 2)) ^^ b
    if s then (if t then 2 else 1,true) else (0,t)

private def reindex (a b : Bool) : Equiv.Perm Row :=
  have h : ∀ a b x, shift a b (shift a b x) = x := by decide
  ⟨shift a b,shift a b,h a b,h a b⟩

private theorem change (p q a b : Bool) (x : Row) :
    mask ((p ^^ (a && q)) ^^ b : Bool) q (reindex a b x) = mask p q x := by
  change mask _ _ (shift a b x) = _
  decide +revert

/-- Two available divisions suffice. If the repeated pair crosses P,
choose either division that it crosses. Otherwise keep the division of P. -/
theorem align {p a b : Pattern} (hp : p.1 < 3) (ha : a.1 = 0) (hb : b.1 = 1)
    {f : Fin 4 → Bool} (hf : (∑ j, bit (f j)) = 0) (ht : turn p f ≠ 1 → p.1 ≠ 2) :
    ∃ d : Pattern, (d = a ∨ d = b) ∧ ∃ (σ : Equiv.Perm Row) (w : Bool),
      (∀ x, side (σ x) = (side x ^^ w : Bool)) ∧ ∀ x j,
      mask (parity d j) (f j) (σ x) = mask (parity p j) (f j) x := by
  obtain ⟨q,rfl⟩ := even_pattern f hf
  have hc : ∀ p q : Pattern, p.1 < 3 → (turn p (parity q) ≠ 1 → p.1 ≠ 2) →
      ∃ s : Bool, ∃ i k : Bool, ∀ j,
        parity (if s then (0,false) else (1,false)) j =
          ((parity p j ^^ (i && parity q j)) ^^ k : Bool) := by
    simp only [turn,Fin.sum_univ_four]
    decide
  obtain ⟨s,i,k,h⟩ := hc p q hp ht
  let d := if s then a else b
  have hd (j : Fin 4) : parity d j =
      ((parity p j ^^ (i && parity q j)) ^^ (k ^^ d.2) : Bool) := by
    rw [← Bool.xor_assoc,← h]
    cases s <;> simp [d,parity,stateBit,ha,hb]
  have hs : ∀ a b x, side (shift a b x) = (side x ^^ b : Bool) := by decide
  refine ⟨d,by cases s <;> simp [d],reindex i (k ^^ d.2),_,hs _ _,?_⟩
  intro x j
  rw [hd,change]

#print axioms patterns
#print axioms align

end
end CutParityLaw.Six
