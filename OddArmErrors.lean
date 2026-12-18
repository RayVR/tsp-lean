import TriangleBudget

/-!
# Exact error at the odd multiples of a period
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {D : V → V → ℕ} {q : V → ℕ} {k : ℕ} {i j l : V}

omit [Fintype V] [DecidableEq V] in
private theorem exact_error (hk : 0 < k) (t r : ℕ)
    (hr : r < k) (h : D i j + q i + q j + 2*r = 2*k*t) :
    armError k q D i j = 2*r := by
  let n := D i j + q i + q j
  have hn : n + 2*r = 2*(k*t) := by rw [← mul_assoc]; exact h
  have he : Even n := by rw [Nat.even_iff]; omega
  have hle : armPrice k q D i j ≤ t := by
    apply (ceilDiv_le_iff_le_mul hk).mpr
    change n / 2 ≤ k * t
    omega
  have ht := arm_total hk q D i j he
  rw [mul_assoc] at ht h
  dsimp only [n] at hn
  have hge : t ≤ armPrice k q D i j := by
    by_contra! hlt
    have hm := Nat.mul_le_mul_left k hlt
    rw [Nat.mul_succ] at hm
    omega
  rw [le_antisymm hle hge] at ht
  omega

omit [Fintype V] [DecidableEq V] in
/-- Three odd multiples of the period give zero error on each edge. -/
theorem odd_arms_exact (hk : 0 < k) (a b c x y z : ℕ)
    (hij : D i j + q i + q j = a + b) (hil : D i l + q i + q l = a + c)
    (hjl : D j l + q j + q l = b + c)
    (ha : a = k*(2*x+1)) (hb : b = k*(2*y+1)) (hc : c = k*(2*z+1)) :
    k ∣ a ∧ k ∣ b ∧ k ∣ c ∧ triError k q D i j l = 0 := by
  refine ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hc⟩,?_⟩
  unfold triError
  rw [exact_error hk (x+y+1) 0 hk (by rw [hij,ha,hb]; ring),
    exact_error hk (x+z+1) 0 hk (by rw [hil,ha,hc]; ring),
    exact_error hk (y+z+1) 0 hk (by rw [hjl,hb,hc]; ring)]
  norm_num

omit [Fintype V] [DecidableEq V] in
/-- The changes of minus one, plus one and minus one give one unit.
The result states the error before and after division by three periods. -/
theorem one_unit_error (hk : 1 < k) (a b c x y z : ℕ)
    (hij : D i j + q i + q j = a + b) (hil : D i l + q i + q l = a + c)
    (hjl : D j l + q j + q l = b + c)
    (ha : a + 1 = k*(2*x+1)) (hb : b = k*(2*y+1) + 1) (hc : c + 1 = k*(2*z+1)) :
    armError k q D i j = 0 ∧ armError k q D j l = 0 ∧ armError k q D i l = 2 ∧
    triError k q D i j l = 1 ∧ triError k q D i j l / (3*k) = 1 / (3*(k:ℝ)) := by
  have hp : 0 < k := by omega
  have h₁ : armError k q D i j = 0 := by
    apply exact_error hp (x+y+1) 0 hp
    rw [hij]
    linarith
  have h₂ : armError k q D j l = 0 := by
    apply exact_error hp (y+z+1) 0 hp
    rw [hjl]
    linarith
  have h₃ : armError k q D i l = 2 := by
    apply exact_error hp (x+z+1) 1 hk
    rw [hil]
    linarith
  norm_num [triError,h₁,h₂,h₃]


#print axioms odd_arms_exact
#print axioms one_unit_error
end
end HalfCuts
