import TwoPort

/-!
# A shore with four labeled ports

The ports can have distinct endpoints. Port zero and one other port supply red edges.
Each of the three choices has weight one third. The two colors must connect the shore internally.
-/

namespace RailBridge.TwoPort

open Finset

abbrev Port := Bool × Bool

def mate : Fin 3 → Port
  | 0 => (false, true)
  | 1 => (true, false)
  | 2 => (true, true)

def ends {V : Type} (a : Port → V) (i : Fin 3) (b : Bool) : V :=
  if b then a (mate i) else a (false, false)

variable {V E : Type} [Fintype E] [DecidableEq E]

/-- Each port contributes one unit of degree to the full graph. -/
structure FourPort (g : E → V × V) (a : Port → V) (B : Finset E) : Prop where
  total : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p)
  price : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
    ∃ S H : Fin 3 → Finset E, (∀ i, Response g (ends a i) false (S i) (H i)) ∧
      2 * (∑ i, ∑ e ∈ H i, w e) ≤ ∑ e ∈ B, w e

/-- If the two ports at each end coincide, one parity bit is necessary. -/
theorem Piece.four_port {g : E → V × V} {a : Bool → V} {B : Finset E} (h : Piece g a B) :
    FourPort g (fun p => a p.1) B := by
  constructor
  · intro f
    rw [h.even f, Fintype.sum_prod_type]
    exact (sum_eq_zero fun _ _ => by rw [Fintype.sum_bool, CharTwo.add_self_eq_zero]).symm
  · intro w hw
    obtain ⟨S, H, hs, hprice⟩ := h.price w hw
    refine ⟨fun i => S (decide (i = 0)), fun i => H (decide (i = 0)), ?_, ?_⟩
    · intro i
      refine ⟨(hs _).red, (hs _).blue, ?_⟩
      intro f
      rw [(hs _).parity]
      fin_cases i <;> simp [ends, mate, CharTwo.add_self_eq_zero]
    · simp only [Fin.sum_univ_three]
      simpa [two_mul, add_assoc] using hprice

#print axioms Piece.four_port

end RailBridge.TwoPort
