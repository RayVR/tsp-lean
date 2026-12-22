import FixedLift.Violation
import SupportExtreme
import CycleMidpoint.Progress

/-!
# Strict gaps at a unique optimum
-/

namespace FundamentalMatch

open Finset FractionalCuts TourHull CutObjectives
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A strict gap at a half-integral optimum persists at a unique optimum
with four ports in each city. The half edges give one Hamiltonian cycle. -/
theorem half_optimum_gap (hn : 3 ≤ Fintype.card V) (r : V)
    {x c : V → V → ℝ} {ρ : ℝ}
    (hx : IsLPOptimum c x) (hh : CycleMidpoint.Half x)
    (hc : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (π : W → V) (R : W) (y p : W → W → ℝ),
      Fintype.card W = 4 * Fintype.card V ∧ π R = r ∧ Circles 2 π R y ∧
      CycleMidpoint.Half y ∧ StrictOptimum p y ∧
      ∀ z ∈ points R, ρ * objective p y < objective p z := by
  have hd (i j) : ∃ k : ℕ, ((2 : ℕ) : ℝ) * x i j = (k : ℝ) := by
    rcases hh i j with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by norm_num [h]⟩
    · exact ⟨2, by simp [h]⟩
  obtain ⟨W, hw, ew, π, R, y, hR, h, _, _, hopt⟩ :=
    lift_gap (d := 2) le_rfl hn r hx.1 hd hc hs ht hgap
  obtain ⟨_, p, N, hp⟩ := hopt hx
  obtain ⟨hstrict, hgap'⟩ := hp N le_rfl
  refine ⟨W, hw, ew, π, R, y, _, h.order, hR, h, ?_, hstrict, hgap'⟩
  obtain ⟨M, H, L, _, _, _, hm₁, hm₂, hm₃, _, _, _, _, _, _, rfl⟩ := h.matchings
  intro i j
  by_cases hM : j = M i
  · exact .inr (.inr (by rw [hM, table_M _ hm₁ hm₂]))
  by_cases hH : j = H i
  · exact .inr (.inl (by rw [hH, table_H _ hm₁ hm₃]; norm_num))
  by_cases hL : j = L i
  · exact .inr (.inl (by rw [hL, table_L _ hm₂ hm₃]; norm_num))
  exact .inl (table_other _ hM hH hL)

/-- A gap at a real point has a witness at an optimal vertex
on the same cities. The expansion can use twice the denominator
as the number of ports in each city. -/
private theorem vertex_gap (hn : 3 ≤ Fintype.card V) (r : V)
    {x c : V → V → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : SubtourFeasible x)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    ∃ (y : V → V → ℝ) (d : ℕ), 2 ≤ d ∧ d ≤ (Fintype.card V ^ 2).factorial ∧
      IsLPOptimum c y ∧ (∀ i j, ∃ k : ℕ, d * y i j = (k : ℝ)) ∧
      ∀ z ∈ points r, ρ * objective c y < objective c z := by
  obtain ⟨u, hu, hmin⟩ := isCompact_subtourFeasible.exists_isMinOn
    ⟨x, hx⟩ (show Continuous (objective c) by
      unfold objective
      fun_prop).continuousOn
  obtain ⟨y, hy, hle, _, _⟩ := extreme_on_support hu c
  have hopt : IsLPOptimum c y := ⟨hy.1, fun _ hw => hle.trans (hmin hw)⟩
  have hg (z) (hz : z ∈ points r) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hopt.2 x hx) hρ) (hgap z hz)
  obtain ⟨d, hd, hub, hk⟩ := extreme_subtour_denominator hy
  by_cases h : 2 ≤ d
  · exact ⟨y, d, h, hub, hopt, hk, hg⟩
  have hd1 : d = 1 := by omega
  subst d
  refine ⟨y, 2, le_rfl, ?_, hopt, ?_, hg⟩
  · have h2 : 2 ≤ Fintype.card V ^ 2 := by nlinarith
    exact h2.trans (Nat.self_le_factorial _)
  · intro i j
    obtain ⟨k, he⟩ := hk i j
    refine ⟨2 * k, ?_⟩
    simp only [Nat.cast_one, one_mul] at he
    rw [he, Nat.cast_mul]

/-- For each nonnegative factor, a strict gap on a real subtour table
persists at a unique optimum of a strict metric. -/
theorem real_gap (hn : 3 ≤ Fintype.card V) (r : V)
    {x c : V → V → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : SubtourFeasible x) (hc : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    ∃ (d : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (π : W → V) (R : W) (y p : W → W → ℝ),
      2 ≤ d ∧ d ≤ (Fintype.card V ^ 2).factorial ∧
      π R = r ∧ Circles d π R y ∧ StrictOptimum p y ∧
      ∀ z ∈ points R, ρ * objective p y < objective p z := by
  obtain ⟨u, d, hd, hub, hu, hk, hg⟩ := vertex_gap hn r hρ hx hgap
  obtain ⟨W, hw, ew, π, R, y, hR, h, _, _, hopt⟩ :=
    lift_gap hd hn r hu.1 hk hc hs ht hg
  obtain ⟨_, p, N, hp⟩ := hopt hu
  obtain ⟨hstrict, hgap'⟩ := hp N le_rfl
  exact ⟨d, W, hw, ew, π, R, y, _, hd, hub, hR, h, hstrict, hgap'⟩

#print axioms half_optimum_gap
#print axioms real_gap

end

end FundamentalMatch
