import TurnWeights

/-!
`internalAcross` and `uncovered` give the two parts of the comb cost.
-/

namespace FractionalCuts

open Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `internalAcross` gives the handle cost in one tooth. -/
def internalAcross (H T : Finset V) (a b : V) : ℝ :=
  if a ∈ T ∧ b ∈ T then delta H a b else 0

/-- `uncovered` gives the handle cost that is not in a tooth. -/
def uncovered (H : Finset V) (teeth : Finset (Finset V)) (a b : V) : ℝ :=
  delta H a b - ∑ T ∈ teeth, internalAcross H T a b

/-- Three cut costs give `internalAcross`. -/
theorem internalAcross_formula (H T : Finset V) (a b : V) :
    internalAcross H T a b =
      (delta (T ∩ H) a b + delta (T ∩ Hᶜ) a b - delta T a b) / 2 := by
  by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
    by_cases haH : a ∈ H <;> by_cases hbH : b ∈ H <;>
    norm_num [internalAcross, delta, haT, hbT, haH, hbH]

omit [Fintype V] in
/-- Disjoint teeth make `uncovered` nonnegative. -/
theorem uncovered_nonneg (H : Finset V) (teeth : Finset (Finset V))
    (hdisjoint : ∀ A ∈ teeth, ∀ B ∈ teeth, A ≠ B → Disjoint A B) (a b : V) :
    0 ≤ uncovered H teeth a b := by
  classical
  by_cases hex : ∃ T ∈ teeth, a ∈ T ∧ b ∈ T
  · obtain ⟨T, hT, haT, hbT⟩ := hex
    have hsum : (∑ U ∈ teeth, internalAcross H U a b) = internalAcross H T a b := by
      apply sum_eq_single T
      · intro U hU hUT
        have hd := hdisjoint U hU T hT hUT
        have hnot : ¬(a ∈ U ∧ b ∈ U) := by
          intro hmem
          exact (Finset.disjoint_left.mp hd) hmem.1 haT
        simp [internalAcross, hnot]
      · intro hTnot
        exact (hTnot hT).elim
    rw [uncovered, hsum]
    simp [internalAcross, haT, hbT]
  · have hsum : (∑ T ∈ teeth, internalAcross H T a b) = 0 := by
      apply sum_eq_zero
      intro T hT
      have hnot : ¬(a ∈ T ∧ b ∈ T) := fun hab => hex ⟨T, hT, hab⟩
      simp [internalAcross, hnot]
    rw [uncovered, hsum, sub_zero]
    exact delta_nonneg H a b

omit [Fintype V] in
/-- `uncovered` and the handle cut cost are equal when no tooth contains the two endpoints. -/
theorem uncovered_eq_delta (H : Finset V) (teeth : Finset (Finset V)) (a b : V)
    (hseparate : ∀ T ∈ teeth, a ∈ T → b ∉ T) :
    uncovered H teeth a b = delta H a b := by
  unfold uncovered
  have hsum : (∑ T ∈ teeth, internalAcross H T a b) = 0 := by
    apply sum_eq_zero
    intro T hT
    by_cases haT : a ∈ T
    · simp [internalAcross, haT, hseparate T hT haT]
    · simp [internalAcross, haT]
  rw [hsum, sub_zero]

theorem two_mul_internal_objective {x : V → V → ℝ}
    (hx : ∀ u v, x u v = x v u) (H A : Finset V) :
    2 * objective (internalAcross H A) x =
      cutWeight x (A ∩ H) + cutWeight x (A ∩ Hᶜ) - cutWeight x A := by
  rw [← objective_mul x (internalAcross H A) 2]
  have hfun : (fun u v => 2 * internalAcross H A u v) =
      fun u v => delta (A ∩ H) u v + delta (A ∩ Hᶜ) u v - delta A u v := by
    funext u v
    rw [internalAcross_formula]
    ring
  rw [hfun]
  have hadd : objective
      (fun u v => delta (A ∩ H) u v + delta (A ∩ Hᶜ) u v - delta A u v) x =
      objective (delta (A ∩ H)) x + objective (delta (A ∩ Hᶜ)) x -
        objective (delta A) x := by
    simp only [objective, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    ring
  rw [hadd, objective_delta hx, objective_delta hx, objective_delta hx]

theorem internal_objective_nonneg {x : V → V → ℝ} (hx : SubtourFeasible x)
    (H A : Finset V) : 0 ≤ objective (internalAcross H A) x := by
  unfold objective
  refine mul_nonneg (by norm_num) (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_)
  refine mul_nonneg ?_ (hx.nonneg u v)
  unfold internalAcross
  split
  · exact delta_nonneg H u v
  · norm_num

theorem objective_nonneg_of_entries {x : V → V → ℝ} (hx : SubtourFeasible x) {c : V → V → ℝ}
    (hc : ∀ a b, 0 ≤ c a b) : 0 ≤ objective c x :=
  mul_nonneg (by norm_num) (sum_nonneg fun a _ =>
    sum_nonneg fun b _ => mul_nonneg (hc a b) (hx.nonneg a b))

#print axioms internalAcross_formula
#print axioms uncovered_nonneg
#print axioms uncovered_eq_delta
#print axioms two_mul_internal_objective

end FractionalCuts
