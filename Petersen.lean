import CutObjectives
import Mathlib.Tactic

/-!
# The Petersen graph

Vertices zero through four form a pentagon. The other five vertices
form a pentagram. A spoke connects each vertex to the vertex five
positions from it.
-/

namespace Petersen
open Finset FractionalCuts
noncomputable section

abbrev City := Fin 10

def neighbors (i : City) : List City :=
  match i.val with
  | 0 => [1,4,5]
  | 1 => [0,2,6]
  | 2 => [1,3,7]
  | 3 => [2,4,8]
  | 4 => [0,3,9]
  | 5 => [0,7,8]
  | 6 => [1,8,9]
  | 7 => [2,5,9]
  | 8 => [3,5,6]
  | _ => [4,6,7]

def adj (i j : City) : Bool := (neighbors i).contains j

def point (i j : City) : ℝ := if adj i j then 2/3 else 0

theorem symm : ∀ i j, adj i j = adj j i := by decide

theorem loopless : ∀ i, adj i i = false := by decide

theorem triangle_free : ∀ v a b, adj v a = true → adj v b = true → adj a b = false := by
  decide

theorem cubic : ∀ i : City, (univ.filter fun j => adj i j).card = 3 := by decide

end
end Petersen
