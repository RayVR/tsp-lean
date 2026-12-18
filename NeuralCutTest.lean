import NeuralCut
import CutBits
import CutHierarchy
import CutEdges

open ModelCut Std.Tactic.BVDecide

namespace NeuralCutTest

/-- The last label has small residuals on each side of the cut. -/
def sample (n seed discount : ℕ) (label : Fin n → ℕ) (i j : Fin n) : BitVec 8 :=
  let potential := fun v : Fin n => 18 + (seed * (v.val + 3) + v.val^2) % 25
  let a := label i
  let b := label j
  let base := potential i + potential j
  BitVec.ofNat 8 <| if i = j then 0
    else if max a b = n - 1 then base + 2 * (min a b % 2) - 1
    else if (a < n / 2) = (b < n / 2) then base - discount
    else base + 10

def training := [sample 7 1 2 Fin.val, sample 7 3 6 (fun i => i.val * 3 % 7)]
def learned := train training
def held := sample 7 11 4 (fun i => i.val * 2 % 7)
def prediction := propose learned held

def initial : Weights := ⟨0, -8, -1, -4⟩

#eval learned
#eval training.map fun c => (loss c (propose initial c), loss c (propose learned c))
#guard training.all fun c => loss c (propose learned c) < loss c (propose initial c)
#guard !verify held (propose initial held)
#guard verify held prediction
#guard (List.finRange 7).filter prediction.side == [2, 5, 6]
#guard (List.finRange 7).filter prediction.outlier == [3]
#guard !verify held { prediction with outlier := fun _ => false }
#guard !verify held { prediction with potential := fun _ => 0 }
#guard !verify held { prediction with side := fun _ => false }

def larger := sample 9 7 4 Fin.val
#guard verify larger (propose learned larger)
#guard (List.range 20).all fun seed =>
  let c := sample 11 (seed + 13) 4 (fun i => i.val * (seed % 10 + 1) % 11)
  let p := propose learned c
  verify c p && (List.finRange 11).countP p.outlier == 1 &&
    (List.finRange 11).countP (fun i => p.side i && !p.outlier i) == 5

/-- Change one edge across the cut to equality. Keep the proposal fixed. -/
def tie (i j : Fin 7) :=
  if min i j = 0 ∧ max i j = 2 then prediction.potential 0 + prediction.potential 2
  else held i j

def asymmetric (i j : Fin 7) := if i = 3 ∧ j = 0 then 0 else held i j

#guard !verify tie prediction
#guard !verify asymmetric prediction
#guard BoolExpr.eval (input held prediction) (circuit 7 8)
#guard !BoolExpr.eval (input tie prediction) (circuit 7 8)
#guard !BoolExpr.eval (input asymmetric prediction) (circuit 7 8)
#guard retain held [prediction] 0 [1, 4, 3, 2, 5, 6]
#guard !retain held [prediction] 0 [2, 1, 5, 4, 6, 3]
#guard retain tie [prediction] 0 [2, 1, 5, 4, 6, 3]

open CheckedWitness TreeBalance

def four (i j : Fin 4) : BitVec 8 :=
  if i = j then 0 else if i.val % 2 = j.val % 2 then 2 else 20

#guard
  let p := propose learned four
  let q := source four 0
  let d := fun _ : Finset (Fin 4) => dirtySet p.outlier
  let v := fun i => ((p.potential i).toNat : ℚ)
  match (List.finRange 4).partition p.side with
  | ([a,b], [x,y]) =>
    let t : BinTree (Fin 4) := .node (.node (.leaf a) (.leaf b)) (.node (.leaf x) (.leaf y))
    verify four p && checkEdges q p.side v ∅ ∅ && checkHierarchy q t d (fun _ => v) 0 &&
      match TourDecomposition.solveChecked t d 0 q 0 with
      | some l =>
        TourDecomposition.rationalPrice q (SelectedCutTours.arcs 0 l 0).toFinset == 44
      | none => false
  | _ => false

def high : Proposal 2 8 := ⟨fun _ => false, fun _ => false, fun _ => 128⟩
#guard BoolExpr.eval (input (fun _ _ => 255) high) (circuit 2 8)
#guard !BoolExpr.eval (input (fun _ _ => 255) { high with side := fun i => i == 0 }) (circuit 2 8)

end NeuralCutTest
