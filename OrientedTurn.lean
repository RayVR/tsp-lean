import PairTurnCost
import CircleTurn
import ConnectedLayers
import UnitClosure

/-!
# One fractional successor at each vertex

The matching edge and the successor receive the full turn.
Each vertex supplies one triangle with integer multiplicity.
-/

namespace FundamentalMatch
open FractionalCuts Finset
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M : W → W}

/-- One unit matching and one half of a permutation. -/
def halfPoint (M : W → W) (F : Equiv.Perm W) (i j : W) : ℝ :=
  (if j = M i then 1 else 0) + (permEdge F i j : ℝ) / 2

/-- The turn at v uses the matching edge and the directed edge from v. -/
def orientedResidual (M : W → W) (F : Equiv.Perm W) : W → W → ℝ :=
  residual (fun i j => (4/3) * halfPoint M F i j) (circleTurn M F)

omit [Fintype W] in
theorem halfPoint_eq (M : W → W) (F : Equiv.Perm W) :
    halfPoint M F = pairPoint M (F.permMatrix ℝ) := by
  funext i j
  simp [halfPoint,permEdge,pairPoint,Equiv.toPEquiv_apply]

omit [Fintype W] in
theorem circleTurn_eq (M : W → W) (F : Equiv.Perm W) (hne : ∀ v, F v ≠ M v) :
    circleTurn M F = fun v i j => pairTurns M (F.permMatrix ℝ) v i j / 3 := by
  funext v i j
  by_cases hi : i = M v
  · subst i
    simp [circleTurn,pairTurns,Equiv.toPEquiv_apply,hne v,Ne.symm (hne v),eq_comm,ite_div]
  by_cases hj : j = M v
  · subst j
    simp [circleTurn,pairTurns,Equiv.toPEquiv_apply,hne v,Ne.symm (hne v),eq_comm,ite_div]
  simp [circleTurn,pairTurns,hi,hj]

theorem orientedResidual_eq (hM : IsMatching M)
    (F : Equiv.Perm W) (hne : ∀ v, F v ≠ M v) :
    orientedResidual M F = used (symmetrizeTurns (pairTurns M (F.permMatrix ℝ))) := by
  rw [orientedResidual,halfPoint_eq,circleTurn_eq M F hne]
  exact pairTurns_residual hM permMatrix_mem_doublyStochastic

/-- Two copies of the matching and one copy of each permutation give all edge counts. -/
theorem orientedResidual_formula (hM : IsMatching M)
    (F : Equiv.Perm W) (hne : ∀ v, F v ≠ M v) (i j : W) :
    3 * orientedResidual M F i j =
      2 * (if j = M i then 1 else 0) + (permEdge F i j : ℝ) +
        (permEdge (F * hM.1.toPerm M) i j : ℝ) := by
  rw [orientedResidual_eq hM F hne,pairTurns_edge hM permMatrix_mem_doublyStochastic]
  simp [permEdge,Equiv.toPEquiv_apply,Equiv.Perm.mul_apply]
  ring

/-- Integral triples imply all first-round Chvátal–Gomory cuts here. -/
theorem orientedResidual_first (hn : 3 ≤ Fintype.card W)
    (hM : IsMatching M) (F : Equiv.Perm W) (hne : ∀ v, F v ≠ M v)
    (hx : SubtourFeasible (halfPoint M F)) :
    HalfCuts.FirstClosure (orientedResidual M F) := by
  rw [halfPoint_eq] at hx
  have hd (v : W) : F.permMatrix ℝ v v = 0 := by
    have h := hx.diag_zero v
    rw [pairPoint,if_neg (Ne.symm (hM.2 v))] at h
    linarith
  have hz (v : W) : F.permMatrix ℝ v (M v) = 0 := by
    simp [Equiv.toPEquiv_apply, hne v, Ne.symm (hne v)]
  have hu := (pairTurns_iff hM permMatrix_mem_doublyStochastic hd hz).mpr hx
  rw [orientedResidual_eq hM F hne]
  apply hu.unit_first hn
  have hi (v i j : W) : ∃ n : ℕ, pairTurns M (F.permMatrix ℝ) v i j = n := by
    refine ⟨(if i = M v then F.permMatrix ℕ v j else 0) +
      (if j = M v then F.permMatrix ℕ v i else 0), ?_⟩
    simp [pairTurns,Equiv.toPEquiv_apply]
  intro i j k
  obtain ⟨a,ha⟩ := hi i j k
  obtain ⟨b,hb⟩ := hi j i k
  obtain ⟨d,hd'⟩ := hi k j i
  refine ⟨a + b + d,?_⟩
  rw [symmetrizeTurns,ha,hb,hd',Nat.cast_add,Nat.cast_add]
  ring

/-- The only necessary cost inequalities are those of the selected turns. -/
theorem orientedResidual_cost_le (hM : IsMatching M)
    (F : Equiv.Perm W) (hne : ∀ v, F v ≠ M v)
    (c : W → W → ℝ) (hc : ∀ i j, c i j = c j i)
    (ht : ∀ v, c (M v) (F v) ≤ c v (M v) + c v (F v)) :
    objective c (orientedResidual M F) ≤ 4/3 * objective c (halfPoint M F) := by
  rw [orientedResidual_eq hM F hne,halfPoint_eq]
  apply pairTurns_cost hM permMatrix_mem_doublyStochastic c hc
  intro v j h
  by_cases hj : F v = j
  · rw [← hj]
    exact ht v
  simp [Equiv.toPEquiv_apply,hj,Ne.symm hj] at h

#print axioms orientedResidual_formula
#print axioms orientedResidual_first
#print axioms orientedResidual_cost_le

end
end FundamentalMatch
