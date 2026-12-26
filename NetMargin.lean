import NetProjection
import DistanceAxes

/-!
# The allowance for projection from a net

The base instance has n cities and diameter at most B. Its cost is t.
The copies multiply its lower bound by m. The port construction has N
cities in total. The proof reserves a strict margin before shortcuts.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

/-- Compare the bound after projection with the allowance on the base.
The coefficient a is the scale before the extra two units of separation. -/
theorem net_margin {m n B t a N r : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ha : 2 ≤ a) (hr : 1 ≤ r) (hB : 0 ≤ B) (ht : t ≤ B*n)
    (h₁ : 64*B ≤ a) (h₂ : 256*B ≤ n) (h₃ : 16*N*r ≤ a*m*n) (hN : 0 ≤ N) :
    4/3 * ((a+2) * (4 * (m * (t + 28*B))) + 2*N) + 2*N*r <
      4*a * (m * (4/3*t + n)) := by
  have ha' : 0 < a := by linarith
  have hm' : 0 < a*m*n := by positivity
  have hcost : 64*m*t ≤ a*m*n := calc
    _ ≤ 64*m*(B*n) := by gcongr
    _ = 64*B*m*n := by ring
    _ ≤ _ := by gcongr
  have hmove : 128*(a+2)*m*B ≤ a*m*n := calc
    _ ≤ 128*(a+a)*m*B := by gcongr
    _ = a*m*(256*B) := by ring
    _ ≤ _ := by gcongr
  have hres : N ≤ N*r := le_mul_of_one_le_right hN hr
  linarith only [hm',hcost,hmove,hres,h₃]

#print axioms net_margin

end
end RailBridge.Layers
