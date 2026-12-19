import HexagonAxis
import HexagonCost

/-!
# Prices for the two pairs of opposite sides

Each price is the sum of the costs of the two sides of one kind in a square.
-/

namespace Hexagon

open Finset

variable {V E : Type}

/-- The total price of the two light edges. -/
def lightPrice (c : Label V E → ℝ) (e : E) : ℝ :=
  ∑ b, c (.inr (.inr (e,b)))

/-- The total price of the two heavy edges. -/
def Wiring.heavyPrice (w : Wiring V E) (c : Label V E → ℝ) (e : E) : ℝ :=
  ∑ b, c (.inr (.inl (w.port (e,b))))

end Hexagon

/-!
# Conditional price of a matching

For a matching slot h, the unit edge after slot h+1 can have two copies.
The cost of the second copy enters the matching price.
-/

namespace Hexagon

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (w : Wiring V E)

def Wiring.unitExtra (c : Label V E → ℝ) (e : E) : ℝ :=
  ∑ b, c (.inl ((w.port (e,b)).1,(w.port (e,b)).2 + 1))

/-- The price when the two light sides cost L and the two heavy sides cost H. -/
noncomputable def squarePrice (H L : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then 3/4 * H + 1/2 * L
  else if n = 2 then L else H + min (L - H) 0 / 2

noncomputable def Wiring.estimate (c : Label V E → ℝ) (P : Finset E) (m : E → ℕ) : ℝ :=
  (∑ t, c (.inl t)) + (∑ e ∈ P, w.unitExtra c e) +
    ∑ e, squarePrice (w.heavyPrice c e) (lightPrice c e) (m e)

end Hexagon

/-!
# Light choices in a fixed matching

All edges use the same two bits. One bit complements all light choices.
The other selects the heavy edges at an active vertex.
-/

namespace Hexagon

open Finset

variable {V E J : Type} (w : Wiring V E)

/-- Activate the optional pair when its price is less than the price of the two heavy edges. -/
noncomputable def Wiring.saving (c : Label V E → ℝ) (e : E) : Bool := by
  classical
  exact decide (lightPrice c e < w.heavyPrice c e)

def Wiring.sample (h : V → Slot) (m : E → ℕ) (B : E → Bool)
    (A : J → V → Bool) (r : J → E → Bool) (j : J) (t z : Bool) : Label V E → ℕ :=
  let s := fun e => r j e ^^ t
  let a := w.anchor h (A j) s z B
  w.axisCount h (w.raised m a) a s z

/-- Price of the four sides of one square. -/
def Wiring.squareCost (c : Label V E → ℝ) (N : Label V E → ℕ) (e : E) : ℝ :=
  (∑ b, (N (.inr (.inl (w.port (e,b)))) : ℝ) * c (.inr (.inl (w.port (e,b))))) +
  (∑ b, (N (.inr (.inr (e,b))) : ℝ) * c (.inr (.inr (e,b))))

end Hexagon

/-!
# Cost of a hexagon table with variable weights

Each square has its own light weight. The objective is the sum of the unit edge costs
and one price term for each square.
-/

namespace Hexagon

open Finset FractionalCuts FundamentalMatch

theorem Wiring.objective_variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (w : Wiring V E) (a : E → ℝ) (c : City V → City V → ℝ) (hc : ∀ u v, c u v = c v u) :
    let d : Label V E → ℝ := fun z => c (w.link z).1 (w.link z).2
    objective c (squareTable w.square step heavy w.light a) =
      (∑ t, d (.inl t)) +
      ∑ e, ((1-a e) * w.heavyPrice d e + a e * lightPrice d e) := by
  intro d
  let f (p : City V) := (c p (w.light p) - c p (heavy p)) / 2
  have hrow (p : City V) :
      (∑ q, c p q * squareTable w.square step heavy w.light a p q) -
        (∑ q, c p q * table step heavy w.light 0 p q) = 2 * (a (w.square.symm p).1 * f p) := by
    simp only [squareTable, table, mul_add, mul_ite, mul_zero, sum_add_distrib,
      sum_ite_eq', mem_univ, if_true, f]
    ring
  have hdiff :
      objective c (squareTable w.square step heavy w.light a) - objective c (w.point 0) =
        ∑ e, a e * ∑ u : Bool × Bool, f (w.square (e, u)) := by
    rw [Wiring.point]
    unfold objective
    rw [← mul_sub, ← sum_sub_distrib]
    simp_rw [hrow, ← mul_sum]
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    rw [← Equiv.sum_comp w.square (fun p => a (w.square.symm p).1 * f p), Fintype.sum_prod_type]
    simp [mul_sum]
  have hsq (e : E) :
      (∑ u : Bool × Bool, f (w.square (e, u))) = lightPrice d e - w.heavyPrice d e := by
    have hlight (s b : Bool) :
        c (w.tip e s b) (w.light (w.tip e s b)) = d (.inr (.inr (e, b))) := by
      rw [w.light_tip]
      cases s
      · rfl
      · simpa [d, Wiring.link] using hc (w.tip e true b) (w.tip e false b)
    have hheavy (s b : Bool) :
        c (w.tip e s b) (heavy (w.tip e s b)) = d (.inr (.inl (w.port (e, s)))) := by
      simp only [Wiring.tip, heavy, d, Wiring.link]
      cases b ^^ w.flip (w.port (e, s))
      · rfl
      · exact hc _ _
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, f, Wiring.square, Equiv.coe_fn_mk,
      hlight, hheavy, lightPrice, Wiring.heavyPrice]
    ring
  have h0 : objective c (w.point 0) = (∑ t, d (.inl t)) + ∑ e, w.heavyPrice d e := by
    rw [w.objective_point 0 c hc]
    have hhv : (∑ t, d (.inr (.inl t))) = ∑ e, w.heavyPrice d e := by
      simpa only [Fintype.sum_prod_type, Wiring.heavyPrice] using
        w.slot_sum (fun v i => d (.inr (.inl (v, i))))
    change (∑ t, d (.inl t)) + (1 - 0) * (∑ t, d (.inr (.inl t))) + _ = _
    rw [hhv]
    ring
  calc
    objective c (squareTable w.square step heavy w.light a)
      = objective c (w.point 0) + ∑ e, a e * ∑ u : Bool × Bool, f (w.square (e, u)) :=
        sub_eq_iff_eq_add'.mp hdiff
    _ = (∑ t, d (.inl t)) + (∑ e, w.heavyPrice d e) +
          ∑ e, a e * (lightPrice d e - w.heavyPrice d e) := by
        simp_rw [h0, hsq]
    _ = (∑ t, d (.inl t)) +
          ∑ e, (w.heavyPrice d e + a e * (lightPrice d e - w.heavyPrice d e)) := by
        rw [add_assoc, ← sum_add_distrib]
    _ = (∑ t, d (.inl t)) +
          ∑ e, ((1 - a e) * w.heavyPrice d e + a e * lightPrice d e) := by
        congr 1
        refine sum_congr rfl fun e _ => ?_
        ring

#print axioms Wiring.objective_variable

end Hexagon
