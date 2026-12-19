import FundamentalLift
import ProjectTour
import SupportExtreme

/-!
# Two Hamiltonian cycles suffice for the metric bound

A common factor holds if and only if free turns work on a subclass of the
Carr–Vempala points. The light weight can be as small as required.
The unit matching and the heavy matching each complete the light matching
to a Hamiltonian cycle.
-/

namespace FundamentalMatch
open Finset FractionalCuts TourHull CutObjectives
noncomputable section

/-- The threshold for the denominator is arbitrary.
The two Hamiltonian cycles use different internal matchings.
The array can select different proportions for the arms. -/
theorem metric_iff_two_cycles (ρ : ℝ) (b : ℕ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      ∀ c : V → V → ℝ, (∀ i, c i i = 0) → (∀ i j, c i j = c j i) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ z ∈ points r, objective c z ≤ ρ * objective c x) ↔
    (∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
      ∀ (r : W) (q : ℕ), b < q →
      ∀ (M H L : W → W), IsMatching M → IsMatching H → IsMatching L →
        (∀ p, M p ≠ H p) → (∀ p, M p ≠ L p) → (∀ p, H p ≠ L p) →
        (fun p u => (if u = M p then 1 else 0) + if u = L p then 1 else 0) ∈ points r →
        (fun p u => (if u = H p then 1 else 0) + if u = L p then 1 else 0) ∈ points r →
        table M H L (1 / (4 * q : ℝ)) ∈
          Set.extremePoints ℝ {y : W → W → ℝ | SubtourFeasible y} →
        ∃ T : W → W → W → ℝ,
          (∀ v i j, 0 ≤ T v i j) ∧ (∀ v i j, T v i j = T v j i) ∧
          (∀ v i, T v i i = 0) ∧ (∀ v i, T v v i = 0) ∧
          (∀ v, ∑ i, used T v i = 2 * (ρ - 1)) ∧
          FractionalCuts.residual (fun i j => ρ * table M H L (1 / (4 * q : ℝ)) i j) T ∈
            convexHull ℝ (points r)) := by
  constructor
  · intro h W _ _ hn r q _ M H L _ _ _ _ _ _ _ _ hx
    exact (metric_detours_iff hn r hx.1 ρ).mp (h W hn r _ hx.1)
  intro h V _ _ hn r x hx c hc0 hc hcn hct
  obtain ⟨y,hy,hcost,_,_⟩ := extreme_on_support hx (fun i j => ρ * c i j)
  rw [objective_mul, objective_mul] at hcost
  obtain ⟨d, hd, _, hscale⟩ := extreme_subtour_denominator hy
  choose k hk using hscale
  let q := (b+1) * d
  have hq : b < q := lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_mul_of_pos_right _ hd)
  let m := fun i j => 2 * (b+1) * k i j
  have hm (i j) : (m i j : ℝ) = ((2*q : ℕ) : ℝ) * y i j := by
    dsimp only [m, q]
    push_cast
    rw [← hk]
    ring
  obtain ⟨R,M,H,L,hR,hpi,hcard,hM,hH,hL,hMH,hML,hHL,_,_,_,_,h₁,h₂,he,hobj,_⟩ :=
    expand_point hn hy.1 (by omega) hm r
  have hden : (2 * ((2*q : ℕ) : ℝ)) = 4 * (q : ℝ) := by push_cast; ring
  rw [hden] at he hobj
  have hall := (metric_detours_iff hcard R he.1 ρ).mpr
    (h _ hcard R q hq M H L hM hH hL hMH hML hHL h₁ h₂ he)
  obtain ⟨z,hz,hzle⟩ := hall (fun p u => c (city p) (city u))
    (fun _ => hc0 _) (fun _ _ => hc _ _) (fun _ _ => hcn _ _) (fun _ _ _ => hct _ _ _)
  rw [hobj c hc0] at hzle
  obtain ⟨w, hw, hle⟩ := project_point hn city hpi R c hc hct hz
  rw [hR] at hw
  exact ⟨w,hw,hle.trans (hzle.trans hcost)⟩

#print axioms metric_iff_two_cycles

end
end FundamentalMatch
