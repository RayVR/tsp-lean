import NineTurnData
import TourCutParity

/-!
# Minimum tour cost for the nine-city turn instance

The proof combines cut parity, four matching edges, and six penalty edges.
-/

namespace NineTurns

open Finset FractionalCuts CutObjectives TourHull HalfCuts

noncomputable section

private def shore : Finset (Fin 9) := {0, 1, 2, 3}
private def outside : Finset (Fin 9) := {4, 5, 6, 7, 8}

private theorem shore_compl : shoreᶜ = outside := by decide

private theorem cut_formula (z : Fin 9 → Fin 9 → ℝ) :
    cutWeight z shore =
      z 0 4 + z 0 5 + z 0 6 + z 0 7 + z 0 8 +
      (z 1 4 + z 1 5 + z 1 6 + z 1 7 + z 1 8) +
      (z 2 4 + z 2 5 + z 2 6 + z 2 7 + z 2 8) +
      (z 3 4 + z 3 5 + z 3 6 + z 3 7 + z 3 8) := by
  rw [cutWeight, crossWeight, shore_compl]
  simp +decide [shore, outside]
  ring_nf

private theorem row_formula (z : Fin 9 → Fin 9 → ℝ) (i : Fin 9) :
    (∑ j, z i j) = z i 0 + z i 1 + z i 2 + z i 3 + z i 4 +
      z i 5 + z i 6 + z i 7 + z i 8 := by
  simp only [Fin.sum_univ_succ]
  simp +decide
  ring_nf

private def leftSet : Finset (Fin 9) := {0, 3, 5, 8}
private def rightSet : Finset (Fin 9) := {1, 2, 4, 7}

private theorem cross_groups_formula (z : Fin 9 → Fin 9 → ℝ) :
    crossWeight z leftSet rightSet =
      z 0 1 + z 0 2 + z 0 4 + z 0 7 +
      (z 3 1 + z 3 2 + z 3 4 + z 3 7) +
      (z 5 1 + z 5 2 + z 5 4 + z 5 7) +
      (z 8 1 + z 8 2 + z 8 4 + z 8 7) := by
  unfold crossWeight
  simp +decide [leftSet, rightSet]
  ring_nf

private theorem left_compl : leftSetᶜ = insert 6 rightSet := by decide
private theorem right_compl : rightSetᶜ = insert 6 leftSet := by decide

private theorem left_cut_formula (z : Fin 9 → Fin 9 → ℝ) :
    cutWeight z leftSet = z 0 6 + z 3 6 + z 5 6 + z 8 6 +
      crossWeight z leftSet rightSet := by
  rw [cutWeight, left_compl]
  simp +decide [crossWeight, leftSet, rightSet]
  ring_nf

private theorem right_cut_formula (z : Fin 9 → Fin 9 → ℝ) :
    cutWeight z rightSet = z 1 6 + z 2 6 + z 4 6 + z 7 6 +
      crossWeight z rightSet leftSet := by
  rw [cutWeight, right_compl]
  simp +decide [crossWeight, leftSet, rightSet]
  ring_nf

private def matching (i j : Fin 9) : ℝ :=
  edgeInd 0 5 i j + edgeInd 1 4 i j + edgeInd 2 7 i j + edgeInd 3 8 i j

private def penalty (i j : Fin 9) : ℝ :=
  edgeInd 0 1 i j + edgeInd 1 3 i j + edgeInd 4 5 i j +
    edgeInd 4 8 i j + edgeInd 5 7 i j + edgeInd 7 8 i j

private def decomposed (i j : Fin 9) : ℝ :=
  2 + delta shore i j + (-2) * matching i j + 2 * penalty i j

private theorem cost_eq_decomposed {i j : Fin 9} (hij : i ≠ j) :
    cost i j = decomposed i j := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [cost, distance, decomposed, matching, penalty, shore, delta, edgeInd] at hij ⊢ <;>
    norm_num

private theorem objective_matching {z : Fin 9 → Fin 9 → ℝ}
    (hz : SubtourFeasible z) :
    objective matching z = z 0 5 + z 1 4 + z 2 7 + z 3 8 := by
  unfold matching
  rw [objective_add, objective_add, objective_add]
  simp only [objective_edge_value hz.symm]

private theorem objective_penalty {z : Fin 9 → Fin 9 → ℝ}
    (hz : SubtourFeasible z) :
    objective penalty z = z 0 1 + z 1 3 + z 4 5 + z 4 8 + z 5 7 + z 7 8 := by
  unfold penalty
  rw [objective_add, objective_add, objective_add, objective_add, objective_add]
  simp only [objective_edge_value hz.symm]

private theorem objective_decomposition {z : Fin 9 → Fin 9 → ℝ}
    (hz : SubtourFeasible z) :
    objective cost z = 18 + cutWeight z shore -
      2 * (z 0 5 + z 1 4 + z 2 7 + z 3 8) +
      2 * (z 0 1 + z 1 3 + z 4 5 + z 4 8 + z 5 7 + z 7 8) := by
  have heq : objective cost z = objective decomposed z := by
    unfold objective
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp [hz.diag_zero]
    · rw [cost_eq_decomposed hij]
  rw [heq]
  unfold decomposed
  rw [objective_add, objective_add, objective_add, objective_mul, objective_mul,
    objective_delta hz.symm, objective_matching hz, objective_penalty hz]
  have hc : objective (fun _ _ : Fin 9 => (2 : ℝ)) z = 18 := by
    convert HalfCuts.objective_const hz 2 using 1
    all_goals norm_num
  rw [hc]
  ring

private theorem matching_le_cut {z : Fin 9 → Fin 9 → ℝ}
    (hz : SubtourFeasible z) :
    z 0 5 + z 1 4 + z 2 7 + z 3 8 ≤ cutWeight z shore := by
  rw [← objective_matching hz, ← objective_delta hz.symm]
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (hz.nonneg i j)
  fin_cases i <;> fin_cases j <;> simp +decide [matching, delta, shore, edgeInd]

/-- Each Hamiltonian tour costs sixteen or more. -/
theorem tour_lower {r : Fin 9} {z : Fin 9 → Fin 9 → ℝ}
    (hz : z ∈ TourHull.points r) :
    16 ≤ objective cost z := by
  by_contra hnot
  have hcost : objective cost z < 16 := lt_of_not_ge hnot
  rw [objective_decomposition hz.1] at hcost
  have hlarge : large shore := by
    exact ⟨by decide, by decide⟩
  obtain ⟨t, ht, hcut⟩ := point_cut_even hz hlarge
  have hedge (i j : Fin 9) : z i j = 0 ∨ z i j = 1 := hz.2.1 i j
  have hle (i j : Fin 9) : z i j ≤ 1 := by
    rcases hedge i j with h | h
    · rw [h]
      norm_num
    · rw [h]
  have hmatch4 : z 0 5 + z 1 4 + z 2 7 + z 3 8 ≤ 4 := by
    linarith [hle 0 5, hle 1 4, hle 2 7, hle 3 8]
  have hpenalty0 : 0 ≤ z 0 1 + z 1 3 + z 4 5 + z 4 8 + z 5 7 + z 7 8 := by
    linarith [hz.1.nonneg 0 1, hz.1.nonneg 1 3, hz.1.nonneg 4 5,
      hz.1.nonneg 4 8, hz.1.nonneg 5 7, hz.1.nonneg 7 8]
  have htlt : t < 3 := by
    rw [hcut] at hcost
    exact_mod_cast (show (t : ℝ) < 3 by linarith)
  have ht12 : t = 1 ∨ t = 2 := by omega
  have ht2 : t = 2 := by
    rcases ht12 with rfl | h
    · have hm := matching_le_cut hz.1
      rw [hcut] at hm hcost
      norm_num at hm hcost
      linarith [hpenalty0]
    · exact h
  rw [ht2] at hcut
  norm_num at hcut
  have hm05 : z 0 5 = 1 := by
    rcases hedge 0 5 with h | h
    · rw [h] at hcost
      linarith [hle 1 4, hle 2 7, hle 3 8]
    · exact h
  have hm14 : z 1 4 = 1 := by
    rcases hedge 1 4 with h | h
    · rw [h] at hcost
      linarith [hle 0 5, hle 2 7, hle 3 8]
    · exact h
  have hm27 : z 2 7 = 1 := by
    rcases hedge 2 7 with h | h
    · rw [h] at hcost
      linarith [hle 0 5, hle 1 4, hle 3 8]
    · exact h
  have hm38 : z 3 8 = 1 := by
    rcases hedge 3 8 with h | h
    · rw [h] at hcost
      linarith [hle 0 5, hle 1 4, hle 2 7]
    · exact h
  have hpenalty :
      z 0 1 = 0 ∧ z 1 3 = 0 ∧ z 4 5 = 0 ∧
      z 4 8 = 0 ∧ z 5 7 = 0 ∧ z 7 8 = 0 := by
    have hsum : z 0 1 + z 1 3 + z 4 5 + z 4 8 + z 5 7 + z 7 8 < 1 := by
      rw [hm05, hm14, hm27, hm38, hcut] at hcost
      linarith
    constructor
    · rcases hedge 0 1 with h | h
      · exact h
      · linarith [hz.1.nonneg 1 3, hz.1.nonneg 4 5, hz.1.nonneg 4 8,
          hz.1.nonneg 5 7, hz.1.nonneg 7 8]
    constructor
    · rcases hedge 1 3 with h | h
      · exact h
      · linarith [hz.1.nonneg 0 1, hz.1.nonneg 4 5, hz.1.nonneg 4 8,
          hz.1.nonneg 5 7, hz.1.nonneg 7 8]
    constructor
    · rcases hedge 4 5 with h | h
      · exact h
      · linarith [hz.1.nonneg 0 1, hz.1.nonneg 1 3, hz.1.nonneg 4 8,
          hz.1.nonneg 5 7, hz.1.nonneg 7 8]
    constructor
    · rcases hedge 4 8 with h | h
      · exact h
      · linarith [hz.1.nonneg 0 1, hz.1.nonneg 1 3, hz.1.nonneg 4 5,
          hz.1.nonneg 5 7, hz.1.nonneg 7 8]
    constructor
    · rcases hedge 5 7 with h | h
      · exact h
      · linarith [hz.1.nonneg 0 1, hz.1.nonneg 1 3, hz.1.nonneg 4 5,
          hz.1.nonneg 4 8, hz.1.nonneg 7 8]
    · rcases hedge 7 8 with h | h
      · exact h
      · linarith [hz.1.nonneg 0 1, hz.1.nonneg 1 3, hz.1.nonneg 4 5,
          hz.1.nonneg 4 8, hz.1.nonneg 5 7]
  obtain ⟨h01, h13, h45, h48, h57, h78⟩ := hpenalty
  have hcross :
      z 0 4 + z 0 5 + z 0 6 + z 0 7 + z 0 8 +
      (z 1 4 + z 1 5 + z 1 6 + z 1 7 + z 1 8) +
      (z 2 4 + z 2 5 + z 2 6 + z 2 7 + z 2 8) +
      (z 3 4 + z 3 5 + z 3 6 + z 3 7 + z 3 8) = 4 := by
    rw [cut_formula] at hcut
    exact hcut
  rw [hm05, hm14, hm27, hm38] at hcross
  have h04 : z 0 4 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h06 : z 0 6 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h07 : z 0 7 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h08 : z 0 8 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h15 : z 1 5 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h16 : z 1 6 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h17 : z 1 7 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h18 : z 1 8 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h24 : z 2 4 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h25 : z 2 5 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h26 : z 2 6 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h28 : z 2 8 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h34 : z 3 4 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h35 : z 3 5 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h36 : z 3 6 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h37 : z 3 7 = 0 := by
    linarith [hz.1.nonneg 0 4, hz.1.nonneg 0 6, hz.1.nonneg 0 7,
      hz.1.nonneg 0 8, hz.1.nonneg 1 5, hz.1.nonneg 1 6, hz.1.nonneg 1 7,
      hz.1.nonneg 1 8, hz.1.nonneg 2 4, hz.1.nonneg 2 5, hz.1.nonneg 2 6,
      hz.1.nonneg 2 8, hz.1.nonneg 3 4, hz.1.nonneg 3 5, hz.1.nonneg 3 6,
      hz.1.nonneg 3 7]
  have h12 : z 1 2 = 1 := by
    have hr := hz.1.row_sum 1
    rw [row_formula] at hr
    rw [hz.1.symm 1 0, h01, h13, hm14, h15, h16, h17, h18,
      hz.1.diag_zero] at hr
    linarith
  have h20 : z 2 0 = 0 := by
    have hr := hz.1.row_sum 2
    rw [row_formula] at hr
    rw [hz.1.symm 2 1, h12, hm27, h24, h25, h26, h28, hz.1.diag_zero] at hr
    linarith [hz.1.nonneg 2 0, hz.1.nonneg 2 3]
  have h23 : z 2 3 = 0 := by
    have hr := hz.1.row_sum 2
    rw [row_formula] at hr
    rw [h20, hz.1.symm 2 1, h12, hm27, h24, h25, h26, h28,
      hz.1.diag_zero] at hr
    linarith
  have h03 : z 0 3 = 1 := by
    have hr := hz.1.row_sum 3
    rw [row_formula] at hr
    rw [hz.1.symm 3 1, h13, hz.1.symm 3 2, h23, hm38,
      h34, h35, h36, h37, hz.1.diag_zero] at hr
    have h30 : z 3 0 = 1 := by linarith
    rw [hz.1.symm 0 3]
    exact h30
  have hAB : crossWeight z leftSet rightSet = 0 := by
    rw [cross_groups_formula]
    rw [h01, hz.1.symm 0 2, h20, h04, h07, hz.1.symm 3 1, h13,
      hz.1.symm 3 2, h23, h34, h37,
      hz.1.symm 5 1, h15, hz.1.symm 5 2, h25, hz.1.symm 5 4, h45, h57,
      hz.1.symm 8 1, h18, hz.1.symm 8 2, h28, hz.1.symm 8 4, h48,
      hz.1.symm 8 7, h78]
    norm_num
  have hcutA := hz.1.subtour leftSet (by decide) (by decide)
  have hcutB := hz.1.subtour rightSet (by decide) (by decide)
  have hrow6 := hz.1.row_sum 6
  rw [left_cut_formula, hAB] at hcutA
  have hBA : crossWeight z rightSet leftSet = 0 := by
    rw [crossWeight_symm hz.1.symm, hAB]
  rw [right_cut_formula, hBA] at hcutB
  rw [row_formula] at hrow6
  linarith [hz.1.diag_zero 6, hz.1.symm 6 0, hz.1.symm 6 1,
    hz.1.symm 6 2, hz.1.symm 6 3, hz.1.symm 6 4, hz.1.symm 6 5,
    hz.1.symm 6 7, hz.1.symm 6 8]

#print axioms tour_lower

end
end NineTurns
