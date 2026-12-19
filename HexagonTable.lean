import HexagonEdges
import SquareWeights

/-!
# A square table on the expanded graph

Each of the six cities at a vertex has a unit edge, a heavy edge and a light edge.
-/

namespace Hexagon

open Finset FundamentalMatch

variable {V E : Type} (w : Wiring V E)

/-- The two sides of a slot are the endpoints of its heavy edge. -/
def heavy : City V → City V := fun p => (p.1,p.2.1,!p.2.2)

/-- Each unit edge connects two consecutive slots on a six-cycle. -/
def step : City V → City V := fun p =>
  if p.2.2 then (p.1,p.2.1+1,false) else (p.1,p.2.1-1,true)

def Wiring.square : (E × Bool × Bool) ≃ City V where
  toFun x := w.tip x.1 x.2.1 x.2.2
  invFun p :=
    let t := w.port.symm (p.1,p.2.1)
    (t.1,t.2,p.2.2 ^^ w.flip (p.1,p.2.1))
  left_inv := by
    rintro ⟨e,b,c⟩
    simp [tip,Bool.xor_assoc]
  right_inv := by
    rintro ⟨v,i,b⟩
    simp [tip,Bool.xor_assoc]

def Wiring.light (p : City V) : City V :=
  let z := w.square.symm p
  w.square (z.1,!z.2.1,z.2.2)

theorem Wiring.light_tip (e : E) (s b : Bool) :
    w.light (w.tip e s b) = w.tip e (!s) b := by
  change w.light (w.square (e,s,b)) = w.square (e,!s,b)
  simp [light]

theorem Wiring.heavy_tip (e : E) (s b : Bool) :
    heavy (w.tip e s b) = w.tip e s (!b) := by
  simp only [tip,heavy]
  cases b <;> cases w.flip (w.port (e,s)) <;> rfl

noncomputable def Wiring.point [DecidableEq V] (a : ℝ) : City V → City V → ℝ :=
  table step heavy w.light a

end Hexagon
