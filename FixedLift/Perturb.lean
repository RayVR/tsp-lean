import FixedLift.Expose
import TourHull

/-!
# A strict metric that preserves a strict gap
-/

namespace FundamentalMatch

open Finset FractionalCuts TourHull CutObjectives
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The cost is positive off the diagonal. All triangles with distinct
consecutive cities have strict slack. The subtour minimum occurs only at x. -/
structure StrictOptimum (c x : V → V → ℝ) : Prop where
  diag : ∀ i, c i i = 0
  symm : ∀ i j, c i j = c j i
  pos : ∀ i j, i ≠ j → 0 < c i j
  strict : ∀ i j k, i ≠ j → j ≠ k → c i k < c i j + c j k
  optimum : IsLPOptimum c x
  unique : ∀ y, SubtourFeasible y → objective c y = objective c x → y = x

/-- An added nonnegative multiple of a second optimal cost preserves uniqueness. -/
theorem StrictOptimum.add {p c x : V → V → ℝ} (hp : StrictOptimum p x)
    (hc : IsLPOptimum c x) (hd : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) (n : ℕ) :
    StrictOptimum (fun i j ↦ n * c i j + p i j) x := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨fun i => by simp [hd, hp.diag], ?_, ?_, ?_, ⟨hc.1, ?_⟩, ?_⟩
  · intro i j
    rw [hs i j, hp.symm i j]
  · intro i j hij
    have hcij : 0 ≤ c i j := by
      have h := ht i j i
      rw [hd, hs j i] at h
      linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hn hcij) (hp.pos i j hij)
  · intro i j k hij hjk
    have h := mul_le_mul_of_nonneg_left (ht i j k) hn
    rw [mul_add] at h
    linarith [hp.strict i j k hij hjk]
  · intro y hy
    rw [objective_add, objective_add, objective_mul, objective_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hc.2 y hy) hn) (hp.optimum.2 y hy)
  · intro y hy he
    rw [objective_add, objective_add, objective_mul, objective_mul] at he
    apply hp.unique y hy
    linarith [mul_le_mul_of_nonneg_left (hc.2 y hy) hn, hp.optimum.2 y hy]

/-- One perturbation preserves the vertex and the strict gap for all
sufficiently large multiples of the initial cost. -/
theorem perturb_gap {c x : V → V → ℝ} {ρ : ℝ} (r : V)
    (hx : x ∈ Set.extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y})
    (hc : IsLPOptimum c x) (hd : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    ∃ (p : V → V → ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      let d := fun i j ↦ (n : ℝ) * c i j + p i j
      StrictOptimum d x ∧ ∀ z ∈ points r, ρ * objective d x < objective d z := by
  obtain ⟨p, hp₀, hps, hpp, hpt, hfeas, hu⟩ := exists_strict_metric_unique_optimum hx
  have hp : StrictOptimum p x :=
    ⟨hp₀, hps, hpp, hpt, ⟨hfeas, fun y hy => (hu y hy).1⟩, fun y hy => (hu y hy).2⟩
  let bound := fun z => (ρ * objective p x - objective p z) /
    (objective c z - ρ * objective c x)
  obtain ⟨B, hB⟩ := ((points_finite r).image bound).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨p, N, ?_⟩
  intro n hn
  refine ⟨hp.add hc hd hs ht n, ?_⟩
  intro z hz
  have hz' : bound z < (n : ℝ) :=
    lt_of_le_of_lt (hB (Set.mem_image_of_mem bound hz)) (hN.trans_le (by exact_mod_cast hn))
  have h := (div_lt_iff₀ (sub_pos.mpr (hgap z hz))).mp hz'
  rw [objective_add, objective_add, objective_mul, objective_mul]
  linarith

#print axioms perturb_gap

end

end FundamentalMatch
