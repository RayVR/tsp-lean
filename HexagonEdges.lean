import Hexagon

/-!
# Edges of the expanded graph

A quotient edge has two light sides. The other two kinds of edges
use the slots at the vertices as labels.
-/

namespace Hexagon

open Finset

abbrev Label (V E : Type) := (V × Slot) ⊕ (V × Slot) ⊕ (E × Bool)

variable {V E : Type} (w : Wiring V E)

def Wiring.link : Label V E → City V × City V
  | .inl (v,i) => ((v,i,true), (v,i+1,false))
  | .inr (.inl (v,i)) => ((v,i,false), (v,i,true))
  | .inr (.inr (e,b)) => (w.tip e false b, w.tip e true b)

theorem Wiring.link_distinct (a : Label V E) : (w.link a).1 ≠ (w.link a).2 := by
  rcases a with ⟨v,i⟩ | ⟨v,i⟩ | ⟨e,b⟩
  · simp [link]
  · simp [link]
  exact fun h => w.distinct e (congrArg (fun p : City V => p.1) h)

/-- Multiplicities for one walk, one correction at each vertex and one bit on each edge. -/
def Wiring.count (m : E → ℕ) (q : V → Option Slot) (r : E → Bool) : Label V E → ℕ
  | .inl (v,i) => unitCount (pair (m ∘ w.edge v)) (q v) (w.view v r) i
  | .inr (.inl (v,i)) => heavyCount (m ∘ w.edge v) (q v) (w.view v r) i
  | .inr (.inr (e,b)) => lightCount (m e) (r e) b

/-- The total load limits for nine walks. -/
def cap : Label V E → ℕ
  | .inl _ => 12
  | .inr (.inl _) => 8
  | .inr (.inr _) => 4

theorem Wiring.port_edge (e : E) (s : Bool) :
    w.edge (w.port (e,s)).1 (w.port (e,s)).2 = e := by
  simp [edge]

theorem Wiring.slot_sum [Fintype V] [Fintype E] {A : Type} [AddCommMonoid A]
    (f : V → Slot → A) :
    (∑ v, ∑ i, f v i) = ∑ e, ∑ s, f (w.port (e,s)).1 (w.port (e,s)).2 := by
  simpa only [Fintype.sum_prod_type] using
    (Equiv.sum_comp w.port (fun p => f p.1 p.2)).symm

end Hexagon
