import TspLean

open BranchingDemidenkoWitness

example : pathCost 0 [1, 2, 3, 4, 5, 7, 6] = 50 := by
  exact costs.1

namespace FourCities

open TourDecomposition TreeBalance

def tree : BinTree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

def cost (i j : Fin 4) : ℚ :=
  if i = j then 0 else if i.val / 2 = j.val / 2 then 1 else 3

/-- Opposite signs select different tours. One exception permits four crossings. -/
def reversed (i j : Fin 4) : ℚ := -cost i j

#guard solveChecked tree (fun _ => ∅) 0 cost 0 == some [1, 2, 3]
#guard solveChecked tree (fun _ => ∅) 0 reversed 0 == none
#guard solveChecked tree (fun _ => {0}) 1 reversed 0 == some [2, 1, 3]
#guard FindDefect.findDefect tree.sides reversed 0 == none
#guard FindDefect.findDefect tree.sides reversed 1 == some {0}
#guard AutoSolve.solveGlobal tree reversed 0 0 == none
#guard Quartet.exceptions cost == ∅
#guard Quartet.exceptions reversed == {0}
#guard Quartet.solve cost 0 == [1, 2, 3]
#guard Quartet.solve reversed 0 == [2, 1, 3]
#guard Quartet.quartetBreakpoints cost == {1}
#guard Quartet.robustExceptions cost (99/100) == ∅
#guard Quartet.robustExceptions cost 1 == {0}
#guard Quartet.robustSolve cost (99/100) cost 0 == [1, 2, 3]
#guard Quartet.exceptions QuartetFive.q == {0}
#guard Quartet.solve QuartetFive.q 0 == [1, 2, 3, 4]
#guard Quartet.solve (fun _ _ : Fin 1 => 4) 0 == []
#guard solveChecked (.leaf 0) (fun _ => ∅) 0 (fun _ _ : Fin 1 => 0) 0 == some []
#guard !accepts (.node tree (.leaf 0)) (fun _ => ∅) 0 cost
#guard !accepts tree (fun _ => {0}) 0 cost
#guard !accepts tree (fun _ => ∅) 0 (fun i j => if i < j then 1 else 0)

end FourCities
