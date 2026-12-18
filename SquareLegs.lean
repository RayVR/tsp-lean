import SquarePorts

/-!
# The two legs at a matched mark

Each triangle has one matched mark. Its other two internal edges connect the
opposite rail to the other rails. These edges are the legs.
-/

namespace RailBridge

open Finset

variable {I : Type} [DecidableEq I]

def leg (R : Equiv.Perm (I × Bool)) (p : I × Bool) (k : Bool) : I × Bool :=
  if k then R (R p) else R p

def rootMark (R : Equiv.Perm (I × Bool)) (D : Finset I) (p : I × Bool) : I × Bool :=
  if (R p).1 ∈ D then R p else R (R p)

def legIndex (R : Equiv.Perm (I × Bool)) (D : Finset I) (p : I × Bool) : Bool :=
  decide ((R p).1 ∈ D)

variable (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))

include htri hD

theorem leg_recover (p : I × Bool) (hp : p.1 ∈ D) (k : Bool) :
    (leg R p k).1 ∉ D ∧ rootMark R D (leg R p k) = p ∧
      legIndex R D (leg R p k) = k := by
  have hh := hD p
  have h₁ : (R p).1 ∉ D := by
    intro h
    simp only [if_pos hp, if_pos h] at hh
    omega
  have h₂ : (R (R p)).1 ∉ D := by
    intro h
    simp [hp, h, h₁] at hh
  cases k <;> simp [leg, rootMark, legIndex, htri, h₁, h₂, hp]

theorem leg_root (p : I × Bool) (hp : p.1 ∉ D) :
    (rootMark R D p).1 ∈ D ∧ leg R (rootMark R D p) (legIndex R D p) = p := by
  have hh := hD p
  by_cases h : (R p).1 ∈ D
  · simp [leg, legIndex, rootMark, h, htri]
  · have h' : (R (R p)).1 ∈ D := by
      by_contra hn
      simp [hp, h, hn] at hh
    simp [leg, legIndex, rootMark, h, h', htri]

/-- The two legs of each matched mark index all unmatched marks. -/
def legEquiv (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ)) :
    ({p : I × Bool // p.1 ∈ D} × Bool) ≃ {p : I × Bool // p.1 ∉ D} where
  toFun j := ⟨leg R j.1.val j.2, (leg_recover R D htri hD _ j.1.property j.2).1⟩
  invFun p := (⟨rootMark R D p.val, (leg_root R D htri hD _ p.property).1⟩, legIndex R D p.val)
  left_inv j := by
    obtain ⟨_, he, hk⟩ := leg_recover R D htri hD _ j.1.property j.2
    exact Prod.ext (Subtype.ext he) hk
  right_inv p := Subtype.ext (leg_root R D htri hD _ p.property).2

/-- The two ends of a square lie at different matched marks. -/
theorem leg_twin_ne
    (hR : ∀ p, p.1 ≠ (R p).1) (p : I × Bool) (hp : p.1 ∉ D) :
    rootMark R D p ≠ rootMark R D (twin p) := by
  have he := (leg_root R D htri hD p hp).2
  have hf := (leg_root R D htri hD (twin p) hp).2
  intro h
  rw [← h] at hf
  let x := rootMark R D p
  have hn (k l : Bool) (ha : leg R x k = p) (hb : leg R x l = twin p) : False := by
    have hh : (leg R x k).1 = (leg R x l).1 := by rw [ha, hb, twin_fst]
    have hd : leg R x k ≠ leg R x l := by rw [ha, hb]; exact (twin_ne _).symm
    cases k <;> cases l
    · exact hd rfl
    · exact hR (R x) hh
    · exact hR (R x) hh.symm
    · exact hd rfl
  exact hn _ _ he hf

end RailBridge
