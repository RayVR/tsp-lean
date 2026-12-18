import LadderChoice
import FundamentalExtreme
import HalfPointFeasible
import TourCertificate

/-!
# Three tours for the two cycle orientations

The three tours have the required edge counts for each direction of the cycle.
-/

namespace LadderSuccess

open Finset FractionalCuts FundamentalMatch TourHull TourCertificate TSPRealTours
open scoped BigOperators

noncomputable section

abbrev City := Fin 8

def F : Equiv.Perm City where
  toFun := ![1, 6, 0, 5, 3, 7, 4, 2]
  invFun := ![2, 0, 7, 4, 6, 3, 1, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def tours : Fin 3 → List City := ![
  [1, 7, 6, 5, 3, 2, 4],
  [2, 4, 6, 7, 5, 1, 3],
  [3, 4, 7, 2, 6, 1, 5]]

theorem matching_M : IsMatching LadderChoice.M := by
  constructor
  · intro v
    fin_cases v <;> rfl
  · intro v
    fin_cases v <;> decide

private theorem F_sameCycle_zero (v : City) : F.SameCycle 0 v := by
  fin_cases v
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨6, rfl⟩

theorem F_cycle : F.IsCycleOn Set.univ := by
  constructor
  · refine ⟨Set.mapsTo_univ F Set.univ, F.injective.injOn, ?_⟩
    intro y _
    exact ⟨F.symm y, Set.mem_univ _, by simp⟩
  · intro x _ y _
    exact (F_sameCycle_zero x).symm.trans (F_sameCycle_zero y)

theorem F_fixedPointFree (v : City) : F v ≠ v := by
  fin_cases v <;> decide

theorem F_avoids_M (v : City) : F v ≠ LadderChoice.M v := by
  fin_cases v <;> decide

theorem base_eq_halfPoint :
    LadderChoice.base = halfPoint LadderChoice.M F := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LadderChoice.base, LadderChoice.M, LadderChoice.H, LadderChoice.L,
      F, table, halfPoint, permEdge, Equiv.toPEquiv_apply]
  all_goals repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  all_goals norm_num
  all_goals decide

private theorem F_matching_cut (S : Finset City) (hS : S.Nonempty)
    (hSp : S ≠ univ) (hM : ∀ v, LadderChoice.M v ∈ S ↔ v ∈ S) :
    4 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, permEdge F i j := by
  revert S
  decide +kernel

theorem base_feasible : SubtourFeasible LadderChoice.base := by
  rw [base_eq_halfPoint]
  rw [halfPoint_feasible_iff matching_M F F_fixedPointFree]
  intro S hS hSp hM
  have h := F_matching_cut S hS hSp hM
  simp only [cutWeight, crossWeight]
  exact_mod_cast h

private theorem H_involutive : Function.Involutive LadderChoice.H := by
  intro v
  fin_cases v <;> rfl

private theorem L_involutive : Function.Involutive LadderChoice.L := by
  intro v
  fin_cases v <;> rfl

private theorem M_fixedPointFree (v : City) : LadderChoice.M v ≠ v := by
  fin_cases v <;> decide

private theorem M_ne_H (v : City) : LadderChoice.M v ≠ LadderChoice.H v := by
  fin_cases v <;> decide

private theorem M_ne_L (v : City) : LadderChoice.M v ≠ LadderChoice.L v := by
  fin_cases v <;> decide

private theorem H_ne_L (v : City) : LadderChoice.H v ≠ LadderChoice.L v := by
  fin_cases v <;> decide

private theorem HL_connected (f : City → Bool)
    (hH : ∀ p, f (LadderChoice.H p) = f p)
    (hL : ∀ p, f (LadderChoice.L p) = f p) :
    ∀ p q, f p = f q := by
  have h01 := hH 0
  have h02 := hL 0
  have h27 := hH 2
  have h75 := hL 7
  have h53 := hH 5
  have h34 := hL 3
  have h46 := hH 4
  simp only [LadderChoice.H, LadderChoice.L] at h01 h02 h27 h75 h53 h34 h46
  intro p q
  fin_cases p <;> fin_cases q <;> aesop

private def shore : Finset City := {0, 1, 3, 5}

private theorem shore_M (p : City) (hp : p ∈ shore) : LadderChoice.M p ∈ shore := by
  fin_cases p <;> simp [shore, LadderChoice.M] at hp ⊢

private theorem shore_H (p : City) (hp : p ∈ shore) : LadderChoice.H p ∈ shore := by
  fin_cases p <;> simp [shore, LadderChoice.H] at hp ⊢

private theorem shore_tight : cutWeight LadderChoice.base shore = 2 := by
  have hc : shoreᶜ = ({2, 4, 6, 7} : Finset City) := by decide
  rw [cutWeight, crossWeight, hc]
  simp [shore, LadderChoice.base, table, LadderChoice.M,
    LadderChoice.H, LadderChoice.L, Fin.sum_univ_eight]
  norm_num

theorem base_extreme :
    LadderChoice.base ∈ Set.extremePoints ℝ {y | SubtourFeasible y} := by
  constructor
  · exact base_feasible
  · intro y hy z hz hopen
    rcases hopen with ⟨s, t, hs, ht, hst, hmix⟩
    have hmix' : ∀ p q,
        s * y p q + t * z p q = table LadderChoice.M LadderChoice.H LadderChoice.L (1 / 2) p q := by
      intro p q
      have h := congrFun (congrFun hmix p) q
      simpa [LadderChoice.base] using h
    have h := convex_decomposition_eq_table (by decide) LadderChoice.M LadderChoice.H
      LadderChoice.L H_involutive L_involutive M_fixedPointFree M_ne_H M_ne_L H_ne_L
      (by norm_num) (by norm_num) hs ht hst hy hz hmix' HL_connected shore
      (by decide) (by decide) shore_M shore_H shore_tight
    simpa [LadderChoice.base] using h

theorem F_symm_avoids_M (v : City) : F.symm v ≠ LadderChoice.M v := by
  fin_cases v <;> decide

theorem tours_valid (i : Fin 3) : IsTour 0 (tours i) := by
  fin_cases i <;> simp [IsTour, tours]
  all_goals intro v
  all_goals fin_cases v <;> simp

private theorem forward_count (u v : City) :
    2 * (if v = LadderChoice.M u then 1 else 0) + permEdge F u v +
        permEdge (F * matching_M.1.toPerm LadderChoice.M) u v =
      ∑ i : Fin 3, pathEdgeCount u v 0 (tours i) 0 := by
  revert u v
  decide +kernel

private theorem reverse_count (u v : City) :
    2 * (if v = LadderChoice.M u then 1 else 0) + permEdge F.symm u v +
        permEdge (F.symm * matching_M.1.toPerm LadderChoice.M) u v =
      ∑ i : Fin 3, pathEdgeCount u v 0 (tours i) 0 := by
  revert u v
  decide +kernel

theorem forward_margins (u v : City) :
    3 * orientedResidual LadderChoice.M F u v =
      ∑ i : Fin 3, tourEdge 0 (tours i) u v := by
  rw [orientedResidual_formula matching_M F F_avoids_M]
  simp_rw [tourEdge_eq_count]
  exact_mod_cast forward_count u v

theorem reverse_margins (u v : City) :
    3 * orientedResidual LadderChoice.M F.symm u v =
      ∑ i : Fin 3, tourEdge 0 (tours i) u v := by
  rw [orientedResidual_formula matching_M F.symm F_symm_avoids_M]
  simp_rw [tourEdge_eq_count]
  exact_mod_cast reverse_count u v

theorem forward_residual_mem_tour_hull :
    orientedResidual LadderChoice.M F ∈ convexHull ℝ (points 0) := by
  apply mem_convexHull_of_scaled_tours (by decide) 0 3 (by decide)
      (fun _ : Fin 3 => 1) tours tours_valid
  · decide
  · intro u v
    simpa using forward_margins u v

theorem reverse_residual_mem_tour_hull :
    orientedResidual LadderChoice.M F.symm ∈ convexHull ℝ (points 0) := by
  apply mem_convexHull_of_scaled_tours (by decide) 0 3 (by decide)
      (fun _ : Fin 3 => 1) tours tours_valid
  · decide
  · intro u v
    simpa using reverse_margins u v

#print axioms base_feasible
#print axioms base_extreme
#print axioms forward_residual_mem_tour_hull
#print axioms reverse_residual_mem_tour_hull

end

end LadderSuccess
