import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Boundary conditions for rails with cap edges of price zero

The bits of a route record which unit edges it uses.
Two types of cuts test its boundary. The first type isolates an interval on one rail.
The second type assigns a value to each cap and selects a step on each rail.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

abbrev City (I : Type) (n : ℕ) := I × Fin (n + 1)
abbrev Steps (I : Type) (n : ℕ) := I → Fin n → ZMod 2

def tip (n : ℕ) (p : I × Bool) : City I n :=
  (p.1, if p.2 then Fin.last n else 0)

def endOf (s : I → Fin n) (x : City I n) : I × Bool :=
  (x.1, decide ((s x.1).val < x.2.val))

def band (i : I) (s t : Fin n) (x : City I n) : ZMod 2 :=
  (if x.1 = i ∧ s.val < x.2.val then 1 else 0) +
  (if x.1 = i ∧ t.val < x.2.val then 1 else 0)

def Route (R : Equiv.Perm (I × Bool)) (x y : City I n) (P : Steps I n) : Prop :=
  (∀ i s t, P i s + P i t = band i s t x + band i s t y) ∧
  ∀ (s : I → Fin n) (g : I × Bool → ZMod 2), (∀ p, g p = g (R p)) →
    (∑ i, P i (s i) * (g (i, false) + g (i, true))) = g (endOf s x) + g (endOf s y)

variable {R : Equiv.Perm (I × Bool)} {x y z : City I n} {P Q : Steps I n}

theorem twice (a : ZMod 2) : a + a = 0 := by revert a; decide

omit [Fintype I] [DecidableEq I] in
@[simp] theorem endOf_tip (s : I → Fin n) (p : I × Bool) :
    endOf s (tip n p) = p := by
  obtain ⟨i, b⟩ := p
  cases b <;> simp [endOf, tip, (s i).isLt]

omit [Fintype I] in
@[simp] theorem band_tip (i : I) (s t : Fin n) (p : I × Bool) :
    band i s t (tip n p) = 0 := by
  obtain ⟨j, b⟩ := p
  cases b <;> simp [band, tip, s.isLt, t.isLt, twice]

theorem route_refl (R : Equiv.Perm (I × Bool)) (x : City I n) : Route R x x 0 := by
  simp [Route, twice]

theorem Route.symm (h : Route R x y P) : Route R y x P := by
  constructor
  · intro i s t
    rw [h.1, add_comm (band i s t x)]
  · intro s g hg
    rw [h.2 s g hg, add_comm (g (endOf s x))]

theorem Route.add (h : Route R x y P) (k : Route R y z Q) : Route R x z (P + Q) := by
  constructor
  · intro i s t
    simp only [Pi.add_apply]
    rw [add_add_add_comm, h.1, k.1, add_assoc, ← add_assoc (band i s t y), twice, zero_add]
  · intro s g hg
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [h.2 s g hg, k.2 s g hg, add_assoc, ← add_assoc (g (endOf s y)), twice, zero_add]

theorem route_cap (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    Route R (tip n p) (tip n (R p)) 0 := by
  refine ⟨by simp, ?_⟩
  intro s g hg
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, endOf_tip, hg p, twice]

def oneStep (i : I) (s : Fin n) : Steps I n :=
  fun j t => if j = i ∧ t = s then 1 else 0

theorem route_step (R : Equiv.Perm (I × Bool)) (i : I) (s : Fin n) :
    Route R (i, s.castSucc) (i, s.succ) (oneStep i s) := by
  constructor
  · intro j a b
    have he (t : Fin n) : oneStep i s j t =
        (if i = j ∧ t.val < s.val then 1 else 0) + (if i = j ∧ t.val < s.val + 1 then 1 else 0) := by
      by_cases hij : i = j
      · subst i
        rcases lt_trichotomy t s with h | h | h
        · simp [oneStep, show t.val < s.val by omega, show t.val < s.val + 1 by omega,
            ne_of_lt h, twice]
        · subst t
          simp [oneStep]
        · simp [oneStep, show ¬ t.val < s.val by omega, show ¬ t.val < s.val + 1 by omega, ne_of_gt h]
      · simp [oneStep, hij, Ne.symm hij]
    rw [he, he, add_add_add_comm]
    rfl
  · intro u g _
    rw [Fintype.sum_eq_single i]
    · by_cases h : u i = s
      · simp [oneStep, endOf, h]
      · have he : decide ((u i).val < s.val + 1) = decide ((u i).val < s.val) := by
          apply decide_eq_decide.mpr
          omega
        simp [oneStep, endOf, h, he, twice]
    · intro j hj
      simp [oneStep, hj]

#print axioms route_step

end
end RailBridge.Subdivision
