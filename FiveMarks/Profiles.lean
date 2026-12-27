import FiveMarks.Directions

/-!
# A choice of parts for each list of coefficients

Use one bit per list of coefficients. For each row of parts,
intersect the sets of inputs for which its required words work.
The union over the rows covers the full cube.
-/

namespace RailBridge.FiveMarks
open Finset

/-- Two pairs and one singleton, up to the names of the colors. -/
def word : Fin 15 → Word
  | 0 => ![0,0,1,1,2]
  | 1 => ![0,0,1,2,1]
  | 2 => ![0,0,2,1,1]
  | 3 => ![0,1,0,1,2]
  | 4 => ![0,1,0,2,1]
  | 5 => ![0,2,0,1,1]
  | 6 => ![0,1,1,0,2]
  | 7 => ![0,1,2,0,1]
  | 8 => ![0,2,1,0,1]
  | 9 => ![0,1,1,2,0]
  | 10 => ![0,1,2,1,0]
  | 11 => ![0,2,1,1,0]
  | 12 => ![2,0,0,1,1]
  | 13 => ![2,0,1,0,1]
  | 14 => ![2,0,1,1,0]

/-- The first ten rows have parts of sizes three and two.
The other fifteen have parts of sizes two, two and one. -/
def part (s : Fin 25) : Word :=
  if h : s.val < 10 then
    ![![1,1,0,0,0],
      ![1,0,1,0,0],
      ![1,0,0,1,0],
      ![1,0,0,0,1],
      ![0,1,1,0,0],
      ![0,1,0,1,0],
      ![0,1,0,0,1],
      ![0,0,1,1,0],
      ![0,0,1,0,1],
      ![0,0,0,1,1]] ⟨s.val,h⟩
  else word ⟨s.val-10,by omega⟩

/-- These are the required equality patterns on the five marks.
The labels of the parts must be distinct inside each part.
In the second case the mark in the singleton must have a partner. -/
def tests : Fin 25 → List (Fin 15)
  | 0 => [3,4,6,7,9,10]
  | 1 => [0,1,6,8,9,11]
  | 2 => [0,2,3,5,10,11]
  | 3 => [1,2,4,5,7,8]
  | 4 => [0,1,3,4,13,14]
  | 5 => [0,2,6,7,12,14]
  | 6 => [1,2,9,10,12,13]
  | 7 => [3,5,6,8,12,13]
  | 8 => [4,5,9,11,12,14]
  | 9 => [7,8,10,11,13,14]
  | 10 => [4,5,7,8,9,10,12,13]
  | 11 => [3,5,6,7,10,11,12,14]
  | 12 => [3,4,6,8,9,11,13,14]
  | 13 => [1,2,7,8,9,11,12,14]
  | 14 => [0,2,6,8,10,11,12,13]
  | 15 => [0,1,6,7,9,10,13,14]
  | 16 => [1,2,4,5,10,11,13,14]
  | 17 => [0,1,3,5,9,11,12,13]
  | 18 => [0,2,3,4,9,10,12,14]
  | 19 => [0,2,3,5,7,8,13,14]
  | 20 => [0,1,4,5,6,8,12,14]
  | 21 => [1,2,3,4,6,7,12,13]
  | 22 => [0,1,3,4,7,8,10,11]
  | 23 => [0,2,4,5,6,7,9,11]
  | _ => [1,2,3,5,6,8,9,10]

private def rowTest (s : Fin 25) :=
  allBits 16 (tests s) fun p => passes bases (word p)

private theorem coverage : anyBit (List.finRange 25) rowTest = full 16 := by
  decide +kernel

theorem select_parts (z : Input) :
    ∃ s, ∀ p ∈ tests s, ∃ T, basis T ∧ detects z (word p) T := by
  obtain ⟨j,hj,hz⟩ := index_bits z
  have hh := full_on hj
  rw [← coverage] at hh
  obtain ⟨s,_,hs⟩ := (anyBit_iff _ _ _).mp hh
  refine ⟨s,fun p hp => passes_sound valid_basis z hj hz ?_⟩
  exact (allBits_iff _ _ hj).mp hs p hp

#print axioms select_parts

end RailBridge.FiveMarks
