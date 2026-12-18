namespace CheckedWitness

/-- Evaluate the predicate for each unordered pair in list order. -/
def allPairs {α : Type _} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => xs.all (fun b => p a b) && allPairs p xs

/-- Clean vertices on the selected side of the cut. -/
def cleanSide {n : Nat} (cut dirty : Fin n → Bool) (side : Bool) : List (Fin n) :=
  (List.finRange n).filter (fun i => cut i == side && !dirty i)

end CheckedWitness

namespace ModelCut

variable {n w : Nat}

/-- A proposal contains no costs. Each potential has the same width as a cost. -/
structure Proposal (n w : Nat) where
  side : Fin n → Bool
  outlier : Fin n → Bool
  potential : Fin n → BitVec w

/-- Compare the cost with the sum of the potentials. Use a strict lower bound across the cut. -/
def verify (c : Fin n → Fin n → BitVec w) (p : Proposal n w) : Bool :=
  decide (∀ i j, c i j = c j i ∧
    (i ≠ j → p.outlier i = false → p.outlier j = false →
      ((c i j).toNat ≤ (p.potential i).toNat + (p.potential j).toNat ↔
        p.side i = p.side j)))

end ModelCut

namespace RoadCheck
open CheckedWitness
variable {n : Nat}

/-- Use integer arithmetic on the input table for each quartet. -/
def direct (c : Fin n → Fin n → Nat) (side dirty : Fin n → Bool) : Bool :=
  allPairs (fun i j => decide (c i j = c j i)) (List.finRange n) && allPairs (fun a x =>
    allPairs (fun b y =>
      decide (c a x + c b y < c a b + c x y) &&
      decide (c a x + c b y < c a y + c x b)) (cleanSide side dirty true))
    (cleanSide side dirty false)

def eligible (n : Nat) (s : Array Nat) : Bool :=
  s.size == n && s.all (· ≤ 2) && (s.filter (· == 0)).size ≥ 3 &&
    (s.filter (· == 1)).size ≥ 3 && (s.filter (· == 2)).size ≤ 3

end RoadCheck
