import CliqueTrees

/-!
Cut parity gives one more unit after the missing-tooth count.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A missing tooth meets the handle but has zero internal cost. -/
def missing (x : V → V → ℝ) (H A : Finset V) : Prop :=
  (H ∩ A).Nonempty ∧ objective (internalAcross H A) x = 0

local instance missingDecidable (x : V → V → ℝ) (H : Finset V) :
    DecidablePred (missing x H) := Classical.decPred _

private theorem one_le_internal_objective {x : V → V → ℝ} (hx : SubtourFeasible x)
    (he : ∀ S : Finset V, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ))
    (H A : Finset V) (hne : objective (internalAcross H A) x ≠ 0) :
    1 ≤ objective (internalAcross H A) x := by
  obtain ⟨p, hp⟩ := he (A ∩ H)
  obtain ⟨q, hq⟩ := he (A ∩ Hᶜ)
  obtain ⟨r, hr⟩ := he A
  have hformula := two_mul_internal_objective hx.symm H A
  rw [hp, hq, hr] at hformula
  have hvalue : objective (internalAcross H A) x = (p : ℝ) + q - r := by
    linarith
  have hnonneg := internal_objective_nonneg hx H A
  have hrle : r ≤ p + q := by
    have hrleR : (r : ℝ) ≤ p + q := by linarith
    exact_mod_cast hrleR
  have hrne : r ≠ p + q := by
    intro heq
    rw [heq] at hvalue
    norm_num at hvalue
    exact hne hvalue
  have hrlt : r < p + q := lt_of_le_of_ne hrle hrne
  have hrnext : r + 1 ≤ p + q := by omega
  have hrnextR : (r : ℝ) + 1 ≤ p + q := by exact_mod_cast hrnext
  have hone : (1 : ℝ) ≤ (p : ℝ) + q - r := by linarith
  rwa [hvalue]

/-- `handle_parity` combines odd incidence with cut weights that are multiples of two. -/
theorem handle_parity {x : V → V → ℝ} (hx : SubtourFeasible x)
    (he : ∀ S : Finset V, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ))
    (H : Finset V) (G : Finset (Finset V))
    (hd : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)
    (ho : Odd (hits G H).card) :
    ((hits G H).card : ℝ) + 1 ≤
      cutWeight x H + 2 * ((G.filter (missing x H)).card : ℝ) := by
  classical
  let M := G.filter (missing x H)
  let Q := (hits G H).filter fun A => ¬missing x H A
  change ((hits G H).card : ℝ) + 1 ≤ cutWeight x H + 2 * (M.card : ℝ)
  have hM : M = (hits G H).filter (missing x H) := by
    ext A
    simp only [M, hits, mem_filter, missing]
    aesop
  have hQsub : Q ⊆ G := by
    intro A hA
    exact (mem_filter.mp (mem_filter.mp hA).1).1
  have hQcost : (Q.card : ℝ) ≤ ∑ A ∈ Q, objective (internalAcross H A) x := by
    calc
      (Q.card : ℝ) = ∑ _A ∈ Q, (1 : ℝ) := by simp
      _ ≤ ∑ A ∈ Q, objective (internalAcross H A) x := by
        apply sum_le_sum
        intro A hA
        have hAnot := (mem_filter.mp hA).2
        have hAhit := (mem_filter.mp hA).1
        have hmeet := (mem_filter.mp hAhit).2
        apply one_le_internal_objective hx he H A
        intro hzero
        exact hAnot ⟨hmeet, hzero⟩
  have hQG : (∑ A ∈ Q, objective (internalAcross H A) x) ≤
      ∑ A ∈ G, objective (internalAcross H A) x := by
    exact sum_le_sum_of_subset_of_nonneg hQsub fun A _ _ =>
      internal_objective_nonneg hx H A
  have huncovered : 0 ≤ objective (uncovered H G) x := by
    unfold objective
    refine mul_nonneg (by norm_num) (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_)
    exact mul_nonneg (uncovered_nonneg H G hd u v) (hx.nonneg u v)
  have hcost : (fun u v => delta H u v) = fun u v =>
      uncovered H G u v + ∑ A ∈ G, internalAcross H A u v := by
    funext u v
    simp only [uncovered]
    ring
  have hobjective := congrArg (fun c => objective c x) hcost
  change objective (delta H) x = objective
    (fun u v => uncovered H G u v + ∑ A ∈ G, internalAcross H A u v) x at hobjective
  rw [objective_add, objective_sum, objective_delta hx.symm] at hobjective
  have hcutQ : (Q.card : ℝ) ≤ cutWeight x H := by linarith
  have hcard : (hits G H).card = M.card + Q.card := by
    rw [hM]
    exact (filter_card_add_filter_neg_card_eq_card
      (s := hits G H) (p := missing x H)).symm
  by_cases hMzero : M.card = 0
  · obtain ⟨k, hk⟩ := he H
    obtain ⟨r, hr⟩ := ho
    have hleNat : (hits G H).card ≤ 2 * k := by
      exact_mod_cast (show ((hits G H).card : ℝ) ≤ 2 * (k : ℝ) by
        rw [← hk, hcard, hMzero, zero_add]
        exact hcutQ)
    have hnext : (hits G H).card + 1 ≤ 2 * k := by omega
    rw [hMzero, hk]
    norm_num
    exact_mod_cast hnext
  · have hMpos : (1 : ℝ) ≤ M.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hMzero
    rw [hcard]
    push_cast
    linarith

#print axioms handle_parity

end

end FractionalCuts
