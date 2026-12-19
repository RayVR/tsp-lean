import SquareBits

/-!
# Rail multiplicities along a chain of squares

One edge specifies the matching status and the choice of cross edges for the chain.
A pair of rails between successive squares has no double rail on a matched chain.
On each other chain one rail is double. A row edge then joins the pair.
-/

namespace RailBridge

open Finset

variable {V B : Type} [DecidableEq V] [DecidableEq B]
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B) (q : B × Bool → Bool)

def pairMark (v : V) : Bool := decide ((j (v, false)).1 ∈ D)

def pairDouble (p : V × Bool) : Bool :=
  if a (a p) = p then
    decide ((j p).1 ∉ D) &&
      (if (j p).2 then !(q (j (a p)) ^^ t (a p)) else q (j p) ^^ t p)
  else decide ((j p).1 ∈ D)

def pairRow (p : V × Bool) : Bool :=
  decide ((j p).1 ∉ D) && (q (j p) == pairDouble a j t D q (sidePort a t p true).1)

def pairRepair (h : B × Bool → Bool) (p : V × Bool) : Bool :=
  if a (a p) = p then false else h (j p)

omit [DecidableEq V] in
theorem pairMark_eq (hj : ∀ p, j (twin p) = twin (j p)) (p : V × Bool) :
    pairMark j D p.1 = decide ((j p).1 ∈ D) := by
  obtain ⟨v, _ | _⟩ := p
  · rfl
  · change pairMark j D v = decide ((j (twin (v, false))).1 ∈ D)
    rw [hj]
    rfl

theorem pairDouble_end (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p) (p : B × Bool) :
    pairDouble a j t D q (i p) = decide (p.1 ∈ D) := by
  simp [pairDouble, hi, hji]

theorem pairRow_end (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p) (ha : ∀ p, a (i p) = i (R p)) (p : B × Bool) :
    pairRow a j t D q (i p) = innerBit R (t ∘ i) D q p := by
  cases h : t (i p) <;>
    simp [pairRow, innerBit, rightDouble, sidePort, h, ha, hji, pairDouble_end a j i t D q hi hji]

theorem pairDouble_count
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (p : V × Bool) :
    (if pairMark j D p.1 then 1 else 0) +
      (if pairDouble a j t D q (a p) then 1 else 0) +
      (if pairDouble a j t D q (a (a p)) then 1 else 0) = (1 : ℕ) := by
  rw [pairMark_eq j D hj]
  by_cases hp : a (a p) = p
  · by_cases hm : (j p).1 ∈ D
    · simp [pairDouble, hp, hd p hp, hm]
    · cases he : (j p).2 <;>
        simp [pairDouble, hp, hd p hp, hm, twin, he] <;> split_ifs <;> simp_all
  · obtain ⟨z, rfl⟩ := show ∃ z, i z = p from ⟨_, hij p hp⟩
    simpa [ha, hji, pairDouble_end a j i t D q hi hji] using hD z

theorem pairRow_inside (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (p : V × Bool) (hp : a (a p) = p) (hm : (j p).1 ∉ D) :
    pairRow a j t D q p = true ∨ pairRow a j t D q (a p) = true := by
  have hbit (z : V × Bool) (hz : a (a z) = z) (hmz : (j z).1 ∉ D) (hb : (j z).2 = false) :
      pairRow a j t D q z = true := by
    cases ht : t z <;>
      simp [pairRow, sidePort, pairDouble, ht, hz, hmz, hd z hz, twin, hb]
  cases he : (j p).2
  · exact Or.inl (hbit p hp hm he)
  · exact Or.inr (hbit (a p) (congrArg a hp) (by simpa [hd p hp]) (by simp [hd p hp, twin, he]))

#print axioms pairDouble_count
#print axioms pairRow_inside

end RailBridge
