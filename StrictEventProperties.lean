import StrictEventLoads

/-!
# Local properties of a strict schedule

The scheduled step counts have the required parity, positivity and unique omission.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [DecidableEq I] {L : I → ℕ} {D : Finset I}
  (w : Option (StrictEvent L)) (hv : ∀ z, w = some z → z.edge ∈ D)

include hv

theorem scheduledStep_eq_zero_iff (i : I) (t : Fin (L i)) :
    scheduledStep D w i t = 0 ↔
      w = some (.split i t) := by
  classical
  by_cases hi : i ∈ D
  · simp [scheduledStep, hi]
  constructor
  · intro h
    simp [scheduledStep, hi] at h
  · intro h
    have hv := hv (.split i t) h
    exact (hi hv).elim

theorem scheduledStep_parity (i : I) (t : Fin (L i)) :
    (scheduledStep D w i t : ZMod 2) =
      (strictBase D w i : ZMod 2) := by
  classical
  have htwo : ((2 : ℕ) : ZMod 2) = 0 := by decide
  cases h : w with
  | none =>
      by_cases hi : i ∈ D <;> simp [scheduledStep, strictBase, h, hi]
  | some e =>
      have he := hv e h
      cases e with
      | detach p =>
          by_cases hi : i ∈ D <;> simp [scheduledStep, strictBase, h, hi]
      | split u v =>
          have huD : u ∈ D := by simpa [StrictEvent.edge] using he
          by_cases hi : i = u
          · subst u
            have hb : strictBase D (some (.split i v)) i = 0 := by
              simp [strictBase]
            have hd : scheduledStep D (some (.split i v)) i t = if v = t then 0 else 2 := by
              simp [scheduledStep, huD]
            rw [hb, hd]
            by_cases ht : v = t
            · simp [ht]
            · simp only [ht, if_false, Nat.cast_ofNat, Nat.cast_zero]
              exact htwo
          by_cases hD : i ∈ D <;>
            simp [scheduledStep, strictBase, h, hi, Ne.symm hi, hD, htwo]

theorem scheduledStep_pos (i : I) (t : Fin (L i))
    (h : 0 < strictBase D w i) :
    0 < scheduledStep D w i t := by
  by_contra hz
  have hz' : scheduledStep D w i t = 0 := Nat.eq_zero_of_not_pos hz
  have he := (scheduledStep_eq_zero_iff w hv i t).mp hz'
  simp [he, strictBase] at h

theorem scheduledStep_unique_zero {i : I} (u v : Fin (L i))
    (hu : scheduledStep D w i u = 0) (hv' : scheduledStep D w i v = 0) : u = v := by
  have hu' := (scheduledStep_eq_zero_iff w hv i u).mp hu
  have hv0 := (scheduledStep_eq_zero_iff w hv i v).mp hv'
  rw [hu'] at hv0
  have he := Option.some.inj hv0
  cases he
  rfl

#print axioms scheduledStep_parity
#print axioms scheduledStep_unique_zero

end

end RailBridge.Subdivision
