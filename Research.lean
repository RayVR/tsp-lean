import TspLean

open BranchingDemidenkoWitness

example : pathCost 0 [1, 2, 3, 4, 5, 7, 6] = 50 := by
  exact costs.1
