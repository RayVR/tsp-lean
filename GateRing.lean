import ParityBudget
import GraphBoundary
import RegularGraphPoint
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-!
# A bipartite graph on 48 vertices

The graph has three cells. Edges 10 and 11 connect consecutive cells.
The two paths have five segments each. Each segment has two copies.
-/

namespace GateRing

open Finset RailBridge

abbrev I := Fin 3
abbrev V := I × Fin 16
abbrev E := I × Fin 32

def cell (i : I) : Fin 32 → V × V :=
  ![((i,0),(i,1)), ((i,0),(i,2)), ((i,1),(i,3)), ((i,2),(i,3)),
    ((i,2),(i,3)), ((i,4),(i,5)), ((i,4),(i,6)), ((i,5),(i,7)),
    ((i,6),(i,7)), ((i,6),(i,7)), ((i,6),(i+1,2)), ((i,7),(i+1,3)),
    ((i,0),(i,8)), ((i,0),(i,8)), ((i,8),(i,9)), ((i,8),(i,9)),
    ((i,9),(i,10)), ((i,9),(i,10)), ((i,10),(i,11)), ((i,10),(i,11)),
    ((i,11),(i,4)), ((i,11),(i,4)), ((i,1),(i,12)), ((i,1),(i,12)),
    ((i,12),(i,13)), ((i,12),(i,13)), ((i,13),(i,14)), ((i,13),(i,14)),
    ((i,14),(i,15)), ((i,14),(i,15)), ((i,15),(i,5)), ((i,15),(i,5))]

def edge (e : E) := cell e.1 e.2

def price (e : E) : ℕ :=
  ![12,12,12,0,0,12,12,12,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] e.2

def factorPrice (e : E) : ℕ :=
  ![6,6,6,0,0,6,6,6,0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,0,1,1,0,0,1,1,0,0] e.2

def evenPrice (e : E) : ℕ :=
  ![7,15,15,0,0,7,15,15,0,0,15,15,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7] e.2

def Factor (T : Finset E) : Prop :=
  ∀ q : V → ℕ, ∑ e ∈ T, (q (edge e).1 + q (edge e).2) = 2 * ∑ v, q v

def hit (T : Finset E) (e : E) : ℕ := if e ∈ T then 1 else 0

def Mono (T : Finset E) (a : E × E) : Prop := a.1 ∈ T ↔ a.2 ∈ T

def spend (w : E → ℕ) (H : Finset E) (i : I) : ℕ :=
  ∑ j : Fin 32, w (i,j) * hit H (i,j)

def gate (i : I) : E × E := ((i,10),(i,11))

def arms (i : I) (t : Bool) : E × E :=
  if t then ((i,6),(i,7)) else ((i,1),(i,2))

def path (i : I) (s : Bool) : Fin 7 → E × E :=
  if s then ![((i,0),(i,2)), ((i,22),(i,23)), ((i,24),(i,25)), ((i,26),(i,27)),
    ((i,28),(i,29)), ((i,30),(i,31)), ((i,5),(i,7))]
  else ![((i,0),(i,1)), ((i,12),(i,13)), ((i,14),(i,15)), ((i,16),(i,17)),
    ((i,18),(i,19)), ((i,20),(i,21)), ((i,5),(i,6))]

def joint (i : I) (s : Bool) : Fin 6 → V :=
  if s then ![(i, 1), (i, 12), (i, 13), (i, 14), (i, 15), (i, 5)]
  else ![(i, 0), (i, 8), (i, 9), (i, 10), (i, 11), (i, 4)]

theorem spend_total (w : E → ℕ) (H : Finset E) :
    ∑ e ∈ H, w e = ∑ i, spend w H i := by
  rw [← univ_inter H, ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp [spend, hit, mul_ite]

#print axioms spend_total

end GateRing
