import TurnBalance

/-!
# Forced pairings at a heavy arm

An arm of weight one uses all the pairing mass at its center.
Each positive turn at that center contains the heavy arm.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each nonzero turn at a heavy arm contains that arm. -/
theorem Paired.turn_contains_of_one
    {x : V → V → ℝ} {P : V → V → V → ℝ}
    (hx : SubtourFeasible x) (hP : Paired x P)
    {v i a b : V} (hi : 1 ≤ x v i) (hab : P v a b ≠ 0) :
    a = i ∨ b = i := by
  classical
  let outside : ℝ := ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, P v a b
  have htotal : (∑ a, ∑ b, P v a b) = 2 := by
    calc
      (∑ a, ∑ b, P v a b) = ∑ a, used P v a := by rfl
      _ = ∑ a, x v a := by simp_rw [hP.2]
      _ = 2 := hx.row_sum v
  have hcol : (∑ a ∈ univ.erase i, P v a i) = used P v i := by
    calc
      (∑ a ∈ univ.erase i, P v a i) =
          ∑ a ∈ univ.erase i, P v i a := by
            apply sum_congr rfl
            intro a _
            exact hP.1.symm v a i
      _ = ∑ a, P v i a := by
            rw [← sum_erase_add univ (fun a ↦ P v i a) (mem_univ i)]
            simp [hP.1.diag]
      _ = used P v i := rfl
  have hdecomp : (∑ a, ∑ b, P v a b) = 2 * used P v i + outside := by
    rw [← sum_erase_add univ (fun a ↦ ∑ b, P v a b) (mem_univ i)]
    have hrest : (∑ a ∈ univ.erase i, ∑ b, P v a b) =
        (∑ a ∈ univ.erase i, P v a i) + outside := by
      calc
        (∑ a ∈ univ.erase i, ∑ b, P v a b) =
            ∑ a ∈ univ.erase i,
              (P v a i + ∑ b ∈ univ.erase i, P v a b) := by
                apply sum_congr rfl
                intro a _
                rw [← sum_erase_add univ (fun b ↦ P v a b) (mem_univ i)]
                ring
        _ = (∑ a ∈ univ.erase i, P v a i) + outside := by
              rw [sum_add_distrib]
    rw [hrest, hcol]
    change used P v i + outside + used P v i = 2 * used P v i + outside
    ring
  have hout_nonneg : 0 ≤ outside := by
    dsimp only [outside]
    exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hP.1.nonneg v a b
  have hout_zero : outside = 0 := by
    have hi' : 1 ≤ used P v i := by rw [hP.2]; exact hi
    linarith
  by_contra hnot
  have hai : a ≠ i := fun h ↦ hnot (Or.inl h)
  have hbi : b ≠ i := fun h ↦ hnot (Or.inr h)
  have ha : a ∈ univ.erase i := by simp [hai]
  have hb : b ∈ univ.erase i := by simp [hbi]
  have hone : P v a b ≤ ∑ d ∈ univ.erase i, P v a d :=
    single_le_sum (fun d _ ↦ hP.1.nonneg v a d) hb
  have htwo : (∑ d ∈ univ.erase i, P v a d) ≤ outside := by
    dsimp only [outside]
    exact single_le_sum (fun d _ ↦ sum_nonneg fun e _ ↦ hP.1.nonneg v d e) ha
  have hp_nonneg := hP.1.nonneg v a b
  apply hab
  exact le_antisymm (by linarith) hp_nonneg

/-- The center cost at a heavy arm is the cost against all other marginals. -/
theorem Paired.center_cost_of_one
    {x : V → V → ℝ} {P : V → V → V → ℝ}
    (hx : SubtourFeasible x) (hP : Paired x P)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    {v i : V} (hi : 1 ≤ x v i) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, c a b * P v a b =
      ∑ a ∈ univ.erase i, c i a * x v a := by
  classical
  have hoff {a b : V} (ha : a ≠ i) (hb : b ≠ i) : P v a b = 0 := by
    by_contra hne
    exact (hP.turn_contains_of_one hx hi hne).elim ha hb
  have hrow {a : V} (ha : a ≠ i) : P v i a = x v a := by
    rw [← hP.2 v a]
    unfold used
    rw [← sum_erase_add univ (fun b ↦ P v a b) (mem_univ i)]
    have hzero : (∑ b ∈ univ.erase i, P v a b) = 0 := by
      apply sum_eq_zero
      intro b hb
      exact hoff ha (by simpa using (mem_erase.mp hb).1)
    rw [hzero, zero_add, hP.1.symm v a i]
  have houtside : (∑ a ∈ univ.erase i, ∑ b, c a b * P v a b) =
      ∑ a ∈ univ.erase i, c a i * P v a i := by
    apply sum_congr rfl
    intro a ha
    rw [← sum_erase_add univ (fun b ↦ c a b * P v a b) (mem_univ i)]
    have hazero : (∑ b ∈ univ.erase i, c a b * P v a b) = 0 := by
      apply sum_eq_zero
      intro b hb
      rw [hoff (by simpa using (mem_erase.mp ha).1)
        (by simpa using (mem_erase.mp hb).1), mul_zero]
    rw [hazero, zero_add]
  have hrowi : (∑ b, c i b * P v i b) =
      ∑ b ∈ univ.erase i, c i b * P v i b := by
    rw [← sum_erase_add univ (fun b ↦ c i b * P v i b) (mem_univ i)]
    rw [hP.1.diag, mul_zero, add_zero]
  have hsym : (∑ a ∈ univ.erase i, c a i * P v a i) =
      ∑ a ∈ univ.erase i, c i a * P v i a := by
    apply sum_congr rfl
    intro a _
    rw [hc a i, hP.1.symm v a i]
  have hraw : (∑ a, ∑ b, c a b * P v a b) =
      2 * ∑ a ∈ univ.erase i, c i a * P v i a := by
    rw [← sum_erase_add univ (fun a ↦ ∑ b, c a b * P v a b) (mem_univ i)]
    rw [houtside, hrowi, hsym]
    ring
  calc
    (1 / 2 : ℝ) * ∑ a, ∑ b, c a b * P v a b =
        ∑ a ∈ univ.erase i, c i a * P v i a := by rw [hraw]; ring
    _ = ∑ a ∈ univ.erase i, c i a * x v a := by
      apply sum_congr rfl
      intro a ha
      rw [hrow (by simpa using (mem_erase.mp ha).1)]

/-- Two unit arms force one paired edge. -/
theorem Paired.center_cost_two_units
    {x : V → V → ℝ} {P : V → V → V → ℝ}
    (hx : SubtourFeasible x) (hP : Paired x P)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    {v i j : V} (hij : i ≠ j) (hi : 1 ≤ x v i) (hj : 1 ≤ x v j) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, c a b * P v a b = c i j := by
  rw [hP.center_cost_of_one hx c hc hi]
  have hsum := hx.row_sum v
  let rest := (univ.erase i).erase j
  have hjmem : j ∈ univ.erase i := by simp [hij.symm]
  have hdecomp : (∑ a, x v a) = x v i + x v j + ∑ a ∈ rest, x v a := by
    dsimp only [rest]
    rw [← sum_erase_add univ (fun a ↦ x v a) (mem_univ i)]
    rw [← sum_erase_add (univ.erase i) (fun a ↦ x v a) hjmem]
    ring
  have hrest_nonneg : 0 ≤ ∑ a ∈ rest, x v a :=
    sum_nonneg fun a _ ↦ hx.nonneg v a
  have hxi : x v i = 1 := by linarith
  have hxj : x v j = 1 := by linarith
  have hrest : (∑ a ∈ rest, x v a) = 0 := by linarith
  rw [← sum_erase_add (univ.erase i) (fun a ↦ c i a * x v a)
    hjmem]
  rw [hxj, mul_one]
  have hz : (∑ a ∈ rest, c i a * x v a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have hxa_le : x v a ≤ ∑ d ∈ rest, x v d :=
      single_le_sum (fun d _ ↦ hx.nonneg v d) ha
    have hxa : x v a = 0 := le_antisymm (by linarith) (hx.nonneg v a)
    rw [hxa, mul_zero]
  rw [hz, zero_add]

/-- One unit arm and two half arms force two equally weighted paired edges. -/
theorem Paired.center_cost_one_two_halves
    {x : V → V → ℝ} {P : V → V → V → ℝ}
    (hx : SubtourFeasible x) (hP : Paired x P)
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    {v i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 1 ≤ x v i) (hj : 1 / 2 ≤ x v j) (hk : 1 / 2 ≤ x v k) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, c a b * P v a b =
      (c i j + c i k) / 2 := by
  rw [hP.center_cost_of_one hx c hc hi]
  have hsum := hx.row_sum v
  let rest := ((univ.erase i).erase j).erase k
  have hjmem : j ∈ univ.erase i := by simp [hij.symm]
  have hkmem : k ∈ (univ.erase i).erase j := by
    simp [hik.symm, hjk.symm]
  have hdecomp : (∑ a, x v a) =
      x v i + x v j + x v k + ∑ a ∈ rest, x v a := by
    dsimp only [rest]
    rw [← sum_erase_add univ (fun a ↦ x v a) (mem_univ i)]
    rw [← sum_erase_add (univ.erase i) (fun a ↦ x v a) hjmem]
    rw [← sum_erase_add ((univ.erase i).erase j) (fun a ↦ x v a) hkmem]
    ring
  have hrest_nonneg : 0 ≤ ∑ a ∈ rest, x v a :=
    sum_nonneg fun a _ ↦ hx.nonneg v a
  have hxi : x v i = 1 := by linarith
  have hxj : x v j = 1 / 2 := by linarith
  have hxk : x v k = 1 / 2 := by linarith
  have hrest : (∑ a ∈ rest, x v a) = 0 := by linarith
  rw [← sum_erase_add (univ.erase i) (fun a ↦ c i a * x v a) hjmem]
  rw [← sum_erase_add ((univ.erase i).erase j) (fun a ↦ c i a * x v a) hkmem]
  have hz : (∑ a ∈ rest, c i a * x v a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have hxa_le : x v a ≤ ∑ d ∈ rest, x v d :=
      single_le_sum (fun d _ ↦ hx.nonneg v d) ha
    have hxa : x v a = 0 := le_antisymm (by linarith) (hx.nonneg v a)
    rw [hxa, mul_zero]
  change (∑ a ∈ rest, c i a * x v a) + c i k * x v k + c i j * x v j = _
  rw [hz, hxj, hxk]
  ring

#print axioms Paired.turn_contains_of_one
#print axioms Paired.center_cost_of_one
#print axioms Paired.center_cost_two_units
#print axioms Paired.center_cost_one_two_halves

end

end FractionalCuts
