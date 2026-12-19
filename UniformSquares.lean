import FundamentalLift
import ProjectTour
import SupportExtreme

/-!
# Uniform unequal squares suffice for the metric bound

Each square has the same two alternating weights. The unit edges and the light edges
give a Hamiltonian cycle. The unit edges and the heavy edges give cycles of equal length.
Each light edge joins two of the latter cycles.
-/

namespace FundamentalMatch

open Finset FractionalCuts TourHull CutObjectives

noncomputable section

/-- An arbitrarily small common light weight suffices. The two involutions on the
fractional edges commute. Thus their alternating cycles have length four. -/
theorem metric_iff_uniform_squares (ρ : ℝ) (b : ℕ) :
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
        Function.Commute H L →
        ∀ (F : Type) [DecidableEq F] (π : W → F), Internal π M → Internal π H → FiberConnected π M H →
        (∀ p, π (L p) ≠ π p) → (∀ i, (univ.filter fun p => π p = i).card = 8*q) →
        SubtourFeasible (table M H L (1 / (4 * q : ℝ))) →
        ∀ c : W → W → ℝ, (∀ i, c i i = 0) → (∀ i j, c i j = c j i) →
          (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
          ∃ z ∈ points r, objective c z ≤ ρ * objective c (table M H L (1 / (4 * q : ℝ)))) := by
  constructor
  · intro h W _ _ hn r q _ M H L _ _ _ _ _ _ _ _ F _ π _ _ _ _ _ hx
    exact h W hn r _ hx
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
  obtain ⟨R,M,_,L,hR,hpi,hcard,hM,_,hL,_,hML,_,hMi,_,he,_,h₁,_,_,_,hf,
      H,hH,hMH,hHL,hcomm,hHi,hconn,hs,hobj⟩ := expand_point hn hy.1 (by omega) hm r
  have hden : (2 * ((2*q : ℕ) : ℝ)) = 4 * (q : ℝ) := by push_cast; ring
  rw [hden] at hs hobj
  have hall := h _ hcard R q hq M H L hM hH hL hMH hML hHL h₁ hcomm V city hMi hHi
    hconn he (fun i => (hf i).trans (by ring)) hs
  obtain ⟨z,hz,hzle⟩ := hall (fun p u => c (city p) (city u))
    (fun _ => hc0 _) (fun _ _ => hc _ _) (fun _ _ => hcn _ _) (fun _ _ _ => hct _ _ _)
  rw [hobj c hc0] at hzle
  obtain ⟨w, hw, hle⟩ := project_point hn city hpi R c hc hct hz
  rw [hR] at hw
  exact ⟨w,hw,hle.trans (hzle.trans hcost)⟩

#print axioms metric_iff_uniform_squares

end
end FundamentalMatch
