import ArmResidue

/-!
# Neutral arms

The sum of the three charges is even. If all charges vanish,
all three leaf lengths agree modulo two times the denominator.
-/

namespace HalfCuts

theorem neutral_arms {V : Type} {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (hq : ∀ v, q v < 2 * k) (D : V → V → ℕ)
    (heven : ∀ i j, Even (D i j + q i + q j))
    {a b c : V}
    (hlt : armError k q D a b + D a b +
      (armError k q D a c + D a c) +
      (armError k q D b c + D b c) < 2) :
    k ∣ q a ∧ q b = q a ∧ q c = q a ∧ D a b = 0 ∧ D a c = 0 := by
  let A := armPrice k q D
  have he (i j : V) : armError k q D i j + D i j + q i + q j = 2*(k*A i j) := by
    rw [arm_total hk q D i j (heven i j),mul_assoc]
  have hab := he a b
  have hac := he a c
  have hbc := he b c
  have hsmall {u v w i j : ℕ} (hu : u < 2*k) (hv : v < 2*k)
      (hi : u + w = 2*(k*i)) (hj : v + w = 2*(k*j)) : u = v := by
    rcases lt_trichotomy i j with h|rfl|h
    · have hle := Nat.mul_le_mul_left k h
      rw [Nat.mul_succ] at hle
      omega
    · omega
    · have hle := Nat.mul_le_mul_left k h
      rw [Nat.mul_succ] at hle
      omega
  have hb : q b = q a :=
    hsmall (w := q c) (i := A b c) (j := A a c) (hq b) (hq a) (by omega) (by omega)
  have hc : q c = q a :=
    hsmall (w := q b) (i := A b c) (j := A a b) (hq c) (hq a) (by omega) (by omega)
  exact ⟨⟨A a b,by omega⟩,hb,hc,by omega,by omega⟩

#print axioms neutral_arms
end HalfCuts
