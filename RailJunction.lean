import GraphBoundary
import JoinRank
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-!
# A quotient with four triangles and two long paths

Two copies of each path segment give degree four.
The two paths of seven segments have six internal vertices each.
-/

namespace RailJunction

open Finset RailBridge

abbrev V := Fin 24
abbrev Seg := Fin 4 ⊕ Fin 2 × Fin 7
abbrev E := Fin 12 ⊕ Seg × Bool

def triangle : Fin 12 → V × V :=
  ![(1,2),(2,0),(0,1), (4,5),(5,3),(3,4), (7,8),(8,6),(6,7), (10,11),(11,9),(9,10)]

def short : Fin 4 → V × V :=
  ![(0,9),(3,6),(7,10),(8,11)]

def long : Fin 2 → Fin 7 → V × V :=
  ![![(1,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,4)],
    ![(2,18),(18,19),(19,20),(20,21),(21,22),(22,23),(23,5)]]

def segment : Seg → V × V := Sum.elim short (Function.uncurry long)

def ends : E → V × V := Sum.elim triangle (fun x => segment x.1)

def Perfect (A : Finset E) : Prop :=
  ∀ v, ∃! e, e ∈ A ∧ ((ends e).1 = v ∨ (ends e).2 = v)

def countSeg (A : Finset E) (s : Seg) : ℕ :=
  (if Sum.inr (s,false) ∈ A then 1 else 0) + (if Sum.inr (s,true) ∈ A then 1 else 0)

abbrev Pattern := Bool × Bool × Bool

/-- The three bits record the external choices at ports zero, one and seven. -/
def side (x : Pattern) : Fin 12 → Bool :=
  let r := x.1
  let a := x.2.1
  let c := x.2.2
  ![r && !a, !r && a, !r && !a, r && !a, !r && a, !r && !a,
    r && !c, !r && c, !r && !c, r && !c, !r && c, !r && !c]

def first (x : Pattern) : Fin 2 → Bool :=
  ![x.2.1, x.1 == x.2.1]

def Fits (A : Finset E) (x : Pattern) : Prop :=
  (∀ i, Sum.inl i ∈ A ↔ side x i = true) ∧
  countSeg A (Sum.inl 0) = x.1.toNat ∧
  ∀ i j, countSeg A (Sum.inr (i,j)) =
    (if j.val % 2 = 0 then first x i else !(first x i)).toNat

def triSet : Finset E := univ.image Sum.inl

def railSet (i : Fin 2) : Finset E :=
  univ.image (fun p : Fin 7 × Bool => Sum.inr (Sum.inr (i,p.1),p.2))

def count (T B P : Finset E) := (T ∩ P).card + 2 * (B ∩ P).card

end RailJunction
