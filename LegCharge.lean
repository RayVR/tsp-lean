import Mathlib.Tactic.Ring

/-!
# Charges on triangle legs

Each modular edge identity pays its opposite leg charge.
-/

namespace HalfCuts

/-- The distance from `x` to the next multiple of `k`. -/
def residueCharge (k x : ℕ) : ℕ :=
  if k ∣ x then 0 else k - x % k

/-- A neutral endpoint pays one period on a positive leg. Other endpoints pay their residue. -/
def legCharge (k a x : ℕ) : ℕ :=
  if k ∣ x then if 0 < a then k else 0 else residueCharge k x

private theorem one_leg_charge (k a x u v w : ℕ) (hk : 2 ≤ k)
    (hmod : (a + x + u + v) % k = w % k) :
    legCharge k a x ≤ a + (u + v + w) + (k - 2) * w := by
  by_cases hx : k ∣ x
  · by_cases ha : 0 < a
    · rw [legCharge, if_pos hx, if_pos ha]
      by_cases hw : w = 0
      · subst w
        obtain ⟨t, rfl⟩ := hx
        have hd : k ∣ a + u + v := by
          rw [Nat.dvd_iff_mod_eq_zero]
          simpa [Nat.add_mod, Nat.mul_mod] using hmod
        have hpos : 0 < a + u + v := by omega
        have hle : k ≤ a + u + v := Nat.le_of_dvd hpos hd
        omega
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
        have hkw : k - 2 ≤ (k - 2) * w := by
          exact Nat.le_mul_of_pos_right _ hwpos
        omega
    · rw [legCharge, if_pos hx, if_neg ha]
      exact Nat.zero_le _
  · rw [legCharge, if_neg hx]
    rw [residueCharge, if_neg hx]
    have hk0 : 0 < k := by omega
    have hrlt : x % k < k := Nat.mod_lt x hk0
    have hrpos : 0 < x % k := by
      rw [Nat.pos_iff_ne_zero]
      exact fun hz => hx (Nat.dvd_iff_mod_eq_zero.mpr hz)
    by_cases hw : w = 0
    · subst w
      have hzero : (x + (a + u + v)) % k = 0 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmod
      by_contra hle
      have hsmall : a + u + v < k - x % k := by omega
      have hsumlt : x % k + (a + u + v) < k := by omega
      have htlt : a + u + v < k := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt htlt, Nat.mod_eq_of_lt hsumlt] at hzero
      omega
    · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
      have hkw : k - 1 ≤ w + (k - 2) * w := by
        have heq : w + (k - 2) * w = (k - 1) * w := by
          calc
            w + (k - 2) * w = (1 + (k - 2)) * w := by ring
            _ = (k - 1) * w := by
              congr 1
              omega
        rw [heq]
        exact Nat.le_mul_of_pos_right _ hwpos
      omega

/-- The three modular leg identities pay all endpoint charges. -/
theorem leg_charge (k a b c x y z u v w : ℕ) (hk : 2 ≤ k)
    (ha : (a + x + u + v) % k = w % k)
    (hb : (b + y + u + w) % k = v % k)
    (hc : (c + z + v + w) % k = u % k) :
    legCharge k a x + legCharge k b y + legCharge k c z ≤
      a + b + c + (k + 1) * (u + v + w) := by
  have h₁ := one_leg_charge k a x u v w hk ha
  have h₂ := one_leg_charge k b y u w v hk hb
  have h₃ := one_leg_charge k c z v w u hk hc
  calc
    _ ≤ (a + (u + v + w) + (k - 2) * w) +
        (b + (u + w + v) + (k - 2) * v) +
        (c + (v + w + u) + (k - 2) * u) := by omega
    _ = a + b + c + ((k - 2) + 3) * (u + v + w) := by ring
    _ = _ := by
      have hk' : (k - 2) + 3 = k + 1 := by omega
      rw [hk']

#print axioms leg_charge

end HalfCuts
