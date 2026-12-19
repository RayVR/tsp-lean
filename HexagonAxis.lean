import HexagonEdges

/-!
# Slot counts for independent square weights

The matching slot is h. The two single slots are h+1 and h+2.
The bits `x,y` select the ends of the single edges.
When these bits agree, `z` gives the value of `choice`.
-/

namespace Hexagon

open Finset

/-- A positive choice adds the two light edges of a matching slot. -/
def choice (x y z : Bool) : Bool := if x = y then z else x

/-- The unit after the first single slot may have zero or two copies. -/
def axisUnit (h : Slot) (x y anchor : Bool) (i : Slot) : ℕ :=
  if i = h+1 then (if x && !y && !anchor then 0 else 2) else 1

/-- The two light sides replace the heavy edge at a doubled slot. -/
def axisHeavy (h : Slot) (x y z anchor dbl : Bool) (i : Slot) : ℕ :=
  if i = h then (if dbl then 0 else 1)
  else
    let first := decide (i = h+1)
    if x = y then (if x = first then 1 else if anchor then 2 else 0)
    else if x then 1 else if z = first then 2 else 0

variable {V E : Type} (w : Wiring V E)

/-- An active vertex can connect a new pair of light edges. -/
def Wiring.anchor (h : V → Slot) (A : V → Bool) (r : E → Bool) (z : Bool)
    (B : E → Bool) (v : V) : Bool :=
  A v && B (w.edge v (h v)) &&
    choice (w.view v r (h v + 1)) (w.view v r (h v + 2)) z

def Wiring.extra (a : V → Bool) (e : E) : Bool :=
  a (w.ends e).1 || a (w.ends e).2

def Wiring.raised (m : E → ℕ) (a : V → Bool) (e : E) : ℕ :=
  if m e = 0 && w.extra a e then 2 else m e

/-- The counts for the two single slots, the matching slot and their light sides. -/
def Wiring.axisCount (h : V → Slot) (n : E → ℕ) (a : V → Bool)
    (r : E → Bool) (z : Bool) : Label V E → ℕ
  | .inl (v,i) => axisUnit (h v) (w.view v r (h v+1)) (w.view v r (h v+2)) (a v) i
  | .inr (.inl (v,i)) => axisHeavy (h v) (w.view v r (h v+1)) (w.view v r (h v+2))
      z (a v) (decide (n (w.edge v (h v)) = 2)) i
  | .inr (.inr (e,b)) => lightCount (n e) (r e) b

end Hexagon

/-!
# Axis count averages

The common bit complements the two local bits together.
Each unit count is not more than the limit of its slot.
The sum of heavy counts on a single slot is not more than three times the family size.
-/

namespace Hexagon

open Finset

theorem unit_le (h i : Slot) (x y a : Bool) :
    axisUnit h x y a i ≤ if i = h+1 then 2 else 1 := by
  by_cases hi : i = h + 1
  · cases x <;> cases y <;> cases a <;> simp [axisUnit, hi]
  · simp [axisUnit, hi]

theorem heavy_le (h i : Slot) (x y A B : Bool) (hi : i ≠ h) (hp : A = false → x = y)
    (d : Bool → Bool → Bool) :
    (∑ t : Bool, ∑ z : Bool, axisHeavy h (x ^^ t) (y ^^ t) z
      (A && B && choice (x ^^ t) (y ^^ t) z) (d t z) i) ≤ 2 + 2 * A.toNat := by
  simp only [axisHeavy, hi, ↓reduceIte, choice, Fintype.sum_bool]
  generalize decide (i = h + 1) = f
  cases A
  · have hxy : x = y := hp rfl
    subst hxy
    cases x <;> cases B <;> cases f <;> simp
  · cases x <;> cases y <;> cases B <;> cases f <;> simp

lemma Wiring.view_xor {V E : Type} (w : Wiring V E)
    (v : V) (r : E → Bool) (t : Bool) (s : Slot) :
    w.view v (fun e => r e ^^ t) s = (w.view v r s ^^ t) := by
  dsimp only [Wiring.view]
  cases r (w.edge v s) <;> cases t <;> cases w.flip (v, s) <;> rfl

theorem Wiring.heavy_average {V E J : Type} [Fintype J]
    (w : Wiring V E) (h : V → Slot) (B : E → Bool) (A : J → V → Bool) (r : J → E → Bool)
    (hf : ∀ v, 2 * (univ.filter fun j => A j v = true).card = Fintype.card J)
    (hp : ∀ j v, A j v = false → w.view v (r j) (h v + 1) = w.view v (r j) (h v + 2))
    (n : J → Bool → Bool → E → ℕ) (v : V) (i : Slot) (hi : i ≠ h v) :
    (∑ j, ∑ t : Bool, ∑ z : Bool,
      w.axisCount h (n j t z)
        (w.anchor h (A j) (fun e => r j e ^^ t) z B)
        (fun e => r j e ^^ t) z (.inr (.inl (v,i)))) ≤ 3 * Fintype.card J := by
  have hterm : ∀ j : J,
      (∑ t : Bool, ∑ z : Bool,
        w.axisCount h (n j t z)
          (w.anchor h (A j) (fun e => r j e ^^ t) z B)
          (fun e => r j e ^^ t) z (.inr (.inl (v, i)))) ≤ 2 + 2 * (A j v).toNat := by
    intro j
    have heq :
        (∑ t : Bool, ∑ z : Bool,
          w.axisCount h (n j t z)
            (w.anchor h (A j) (fun e => r j e ^^ t) z B)
            (fun e => r j e ^^ t) z (.inr (.inl (v, i)))) =
        ∑ t : Bool, ∑ z : Bool,
          axisHeavy (h v) (w.view v (r j) (h v + 1) ^^ t) (w.view v (r j) (h v + 2) ^^ t) z
            (A j v && B (w.edge v (h v)) &&
              choice (w.view v (r j) (h v + 1) ^^ t) (w.view v (r j) (h v + 2) ^^ t) z)
            (decide (n j t z (w.edge v (h v)) = 2)) i := by
      refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
      simp only [Wiring.axisCount, Wiring.anchor]
      rw [w.view_xor v (r j) t (h v + 1), w.view_xor v (r j) t (h v + 2)]
    rw [heq]
    exact heavy_le (h v) i (w.view v (r j) (h v + 1)) (w.view v (r j) (h v + 2))
      (A j v) (B (w.edge v (h v))) hi (hp j v)
      (fun t z => decide (n j t z (w.edge v (h v)) = 2))
  have hcard : (∑ j : J, (A j v).toNat) = (univ.filter fun j => A j v = true).card := by
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    cases A j v <;> rfl
  calc
    (∑ j, ∑ t : Bool, ∑ z : Bool,
      w.axisCount h (n j t z)
        (w.anchor h (A j) (fun e => r j e ^^ t) z B)
        (fun e => r j e ^^ t) z (.inr (.inl (v, i))))
        ≤ ∑ j : J, (2 + 2 * (A j v).toNat) := sum_le_sum fun j _ => hterm j
    _ = (∑ _j : J, 2) + 2 * ∑ j : J, (A j v).toNat := by
          rw [sum_add_distrib, ← mul_sum]
    _ = 2 * Fintype.card J + 2 * (univ.filter fun j => A j v = true).card := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card J) 2, hcard]
    _ = 3 * Fintype.card J := by
          rw [hf v]
          omega

#print axioms unit_le
#print axioms heavy_le
#print axioms Wiring.heavy_average

end Hexagon
