import TriangleMeasure

/-!
# A mass and perimeter inequality

A local triple bound controls the price perimeter after integration against a
triple tensor.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [instDecidableEq : DecidableEq V]
variable {U : V → V → V → ℝ}

private theorem weigh_vertex_sum (hu : TripleWeights U) (s : V → ℝ) :
    weigh U (fun a b c ↦ s a + s b + s c) = 3 * ∑ i, s i := by
  have hp := weigh_perimeter hu (fun a b ↦ s a + s b)
  have ho := CutObjectives.objective_potential hu.symmetric hu.feasible.row_sum s
  rw [ho] at hp
  have he : (fun a b c ↦ (s a + s b) + (s a + s c) + (s b + s c)) =
      (2 : ℝ) • (fun a b c ↦ s a + s b + s c) := by
    funext a b c
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, map_smul, smul_eq_mul] at hp
  linarith

private theorem three_terms_le_sum (s : V → ℝ) (hs : ∀ i, 0 ≤ s i)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    s a + s b + s c ≤ ∑ i, s i := by
  have hsubset : ({a, b, c} : Finset V) ⊆ univ := subset_univ _
  have hsum := sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ ↦ hs i)
  simpa [hab, hac, hbc, add_comm, add_left_comm, add_assoc] using hsum

include instDecidableEq

/-- The integrated local bound pays three copies of the price objective. -/
theorem mass_perimeter (hu : TripleWeights U) (f : V → V → ℕ)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (s : V → ℝ) (hs : ∀ i, 0 ≤ s i) (C : ℝ)
    (e : V → V → V → ℝ)
    (hlocal : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      C * ((f a b : ℝ) + f a c + f b c) +
          (1 - ((f a b : ℝ) + f a c + f b c) / 2) * (s a + s b + s c) ≤
        e a b c) :
    3 * C * objective (fun i j ↦ (f i j : ℝ)) (used U) ≤ weigh U e := by
  let F : V → V → V → ℝ := fun a b c ↦ (f a b : ℝ) + f a c + f b c
  let S : V → V → V → ℝ := fun a b c ↦ s a + s b + s c
  let T : ℝ := ∑ i, s i
  let A : ℝ := objective (fun i j ↦ (f i j : ℝ)) (used U)
  have hT : 0 ≤ T := sum_nonneg fun i _ ↦ hs i
  have hF : weigh U F = 3 * A := by
    exact weigh_perimeter hu (fun i j ↦ (f i j : ℝ))
  have hS : weigh U S = 3 * T := weigh_vertex_sum hu s
  have hFS : weigh U (fun a b c ↦ F a b c * S a b c) ≤ T * weigh U F := by
    have hp : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
        F a b c * S a b c ≤ T * F a b c := by
      intro a b c hab hac hbc
      have hsum := three_terms_le_sum s hs (a := a) (b := b) (c := c) hab hac hbc
      have hFn : 0 ≤ F a b c := by
        dsimp [F]
        positivity
      have hST : S a b c ≤ T := by simpa [S, T] using hsum
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hST hFn
    have hw := weigh_le_distinct hu hp
    rw [show (fun a b c ↦ T * F a b c) = T • F by
      funext a b c
      simp] at hw
    rw [map_smul, smul_eq_mul] at hw
    exact hw
  have hmain : weigh U (fun a b c ↦
      C * F a b c + (1 - F a b c / 2) * S a b c) ≤ weigh U e := by
    exact weigh_le_distinct hu fun a b c hab hac hbc ↦ hlocal a b c hab hac hbc
  have hdecomp : weigh U (fun a b c ↦
      C * F a b c + (1 - F a b c / 2) * S a b c) =
      C * weigh U F + weigh U S - (1 / 2 : ℝ) *
        weigh U (fun a b c ↦ F a b c * S a b c) := by
    rw [show (fun a b c ↦ C * F a b c + (1 - F a b c / 2) * S a b c) =
      C • F + S - (1 / 2 : ℝ) • (fun a b c ↦ F a b c * S a b c) by
        funext a b c
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring]
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hdecomp, hF, hS] at hmain
  have hextra : 0 ≤ (2 - A) * T := mul_nonneg (by dsimp [A]; linarith) hT
  change 3 * C * A ≤ weigh U e
  nlinarith

#print axioms mass_perimeter

end
end HalfCuts
