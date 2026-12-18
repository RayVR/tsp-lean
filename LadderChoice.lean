import CircleTurn
import LadderEight
import TourSymmetry

/-!
# Two fixed choices of matching

The two choices give the same obstruction after a permutation of the cities.
-/

namespace LadderChoice

open Finset FractionalCuts FundamentalMatch TourHull TSPRealTours
open scoped BigOperators

noncomputable section

abbrev City := Fin 8

def M : City → City := ![3, 5, 4, 0, 2, 1, 7, 6]
def H : City → City := ![1, 0, 7, 5, 6, 3, 4, 2]
def L : City → City := ![2, 6, 0, 4, 3, 7, 1, 5]

def base : City → City → ℝ := table M H L (1 / 2)

def heavyResidual : City → City → ℝ :=
  residual (fun i j ↦ (4 / 3) * base i j) (circleTurn M H)

def lightResidual : City → City → ℝ :=
  residual (fun i j ↦ (4 / 3) * base i j) (circleTurn M L)

def heavyOrder : City → City := ![0, 2, 6, 1, 3, 4, 7, 5]

def lightOrder : City → City := ![0, 1, 7, 2, 3, 5, 6, 4]

def heavyInverse : City → City := ![0, 3, 1, 4, 5, 7, 2, 6]

def lightInverse : City → City := ![0, 1, 3, 4, 7, 5, 6, 2]

def heavyEquiv : City ≃ City where
  toFun := heavyOrder
  invFun := heavyInverse
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def lightEquiv : City ≃ City where
  toFun := lightOrder
  invFun := lightInverse
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def arm (K : City → City) (v i j : City) : ℕ :=
  if (i = M v ∧ j = K v) ∨ (i = K v ∧ j = M v) then 1 else 0

private def twiceBase (i j : City) : ℕ :=
  (if j = M i then 2 else 0) + (if j = H i then 1 else 0) + (if j = L i then 1 else 0)

/-- The scaled count before subtraction. -/
private def counts (K : City → City) (e : City ≃ City) (a b : City) : Prop :=
  let i := e a
  let j := e b
  2 * twiceBase i j + (∑ v, arm K v i j) =
    (if LadderEight.ladderEdge a b then 2 else 0) +
    (∑ k, arm K i j k) + ∑ k, arm K j i k

private instance (K : City → City) (e : City ≃ City) (a b : City) :
    Decidable (counts K e a b) := by
  unfold counts
  infer_instance

private theorem from_counts (K : City → City) (e : City ≃ City) (a b : City)
    (h : counts K e a b) :
    residual (fun i j ↦ (4 / 3) * base i j) (circleTurn M K) (e a) (e b) =
      LadderEight.point a b := by
  have ha (v i j : City) : (arm K v i j : ℝ) = 3 * circleTurn M K v i j := by
    unfold arm circleTurn
    split <;> norm_num
  have hb (i j : City) : (twiceBase i j : ℝ) = 2 * base i j := by
    simp only [twiceBase, base, table, Nat.cast_add, Nat.cast_ite]
    split_ifs <;> norm_num
  have hp : ((if LadderEight.ladderEdge a b then 2 else 0 : ℕ) : ℝ) =
      3 * LadderEight.point a b := by
    unfold LadderEight.point
    split <;> norm_num
  unfold counts at h
  dsimp only at h
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hp, ha, hb, ← mul_sum, Nat.cast_ofNat] at hc
  unfold FractionalCuts.residual used joined
  linarith only [hc]

theorem heavy_relabel (i j : City) :
    heavyResidual (heavyEquiv i) (heavyEquiv j) = LadderEight.point i j :=
  from_counts H heavyEquiv i j (by revert i j; decide +kernel)

theorem light_relabel (i j : City) :
    lightResidual (lightEquiv i) (lightEquiv j) = LadderEight.point i j :=
  from_counts L lightEquiv i j (by revert i j; decide +kernel)

/-- The unit and heavy matchings give a residual with no tour mixture. -/
theorem heavyResidual_not_mem_tour_hull (r : City) :
    heavyResidual ∉ convexHull ℝ (points r) := by
  intro h
  have hr := hull_relabel heavyEquiv h
  have heq :
      (fun i j ↦ heavyResidual (heavyEquiv i) (heavyEquiv j)) = LadderEight.point := by
    funext i j
    exact heavy_relabel i j
  rw [heq] at hr
  exact LadderEight.point_not_mem_tour_hull r hr

/-- The unit and light matchings give a residual with no tour mixture. -/
theorem lightResidual_not_mem_tour_hull (r : City) :
    lightResidual ∉ convexHull ℝ (points r) := by
  intro h
  have hr := hull_relabel lightEquiv h
  have heq :
      (fun i j ↦ lightResidual (lightEquiv i) (lightEquiv j)) = LadderEight.point := by
    funext i j
    exact light_relabel i j
  rw [heq] at hr
  exact LadderEight.point_not_mem_tour_hull r hr

#print axioms heavyResidual_not_mem_tour_hull
#print axioms lightResidual_not_mem_tour_hull

end

end LadderChoice
