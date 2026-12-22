import FixedLift.Incidence
import FixedLift.Optimal
import FixedLift.Perturb
import ProjectTour

/-!
# One fractional cycle at the given denominator
-/

namespace FundamentalMatch

open Finset FractionalCuts TourHull CutObjectives
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The unit and heavy matchings give a circle in each fiber.
The light matching links different fibers. Its union with each
internal matching is a Hamiltonian cycle. -/
structure Circles (d : ℕ) (π : W → V) (R : W) (y : W → W → ℝ) : Prop where
  onto : Function.Surjective π
  order : Fintype.card W = 2 * d * Fintype.card V
  size : ∀ i, (univ.filter fun p => π p = i).card = 2 * d
  extreme : y ∈ Set.extremePoints ℝ {z : W → W → ℝ | SubtourFeasible z}
  grid : ∀ i j, ∃ k : ℕ, (d : ℝ) * y i j = k
  matchings :
    ∃ M H L : W → W,
      IsMatching M ∧ IsMatching H ∧ IsMatching L ∧
      (∀ p, M p ≠ H p) ∧ (∀ p, M p ≠ L p) ∧ (∀ p, H p ≠ L p) ∧
      Internal π M ∧ Internal π H ∧ (∀ p, π (L p) ≠ π p) ∧ FiberConnected π M H ∧
      (fun p q => (if q = M p then 1 else 0) + if q = L p then 1 else 0) ∈ points R ∧
      (fun p q => (if q = H p then 1 else 0) + if q = L p then 1 else 0) ∈ points R ∧
      y = table M H L (1 / d)

/-- The projection works for all input costs with zero diagonal. -/
theorem fixed_circles {d : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ Fintype.card V)
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ v w, ∃ k : ℕ, d * x v w = (k : ℝ)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (π : W → V) (R : W) (y : W → W → ℝ), π R = r ∧ Circles d π R y ∧
        ∀ c : V → V → ℝ, (∀ i, c i i = 0) →
          objective (fun p q => c (π p) (π q)) y = objective c x := by
  choose m hm using hh
  obtain ⟨R, M, H, L, hR, hπ, _, hM, hH, hL, hm₁, hm₂, hm₃, hi, hj, ho,
    hc, ht₁, ht₂, hext, hden, hobj, hf⟩ :=
    expand_fixed_point (m := m) hd hn hx (fun i j => (hm i j).symm) r
  refine ⟨OneNode m, inferInstance, inferInstance, oneCity, R, _, hR,
    ⟨hπ, ?_, hf, hext, hden, M, H, L, hM, hH, hL, hm₁, hm₂, hm₃, hi,
      hj, ho, hc, ht₁, ht₂, rfl⟩, hobj⟩
  have hs := card_eq_sum_card_fiberwise (s := (univ : Finset (OneNode m)))
    (t := (univ : Finset V)) (f := oneCity) (fun _ _ => mem_univ _)
  simpa only [hf, card_univ, sum_const, smul_eq_mul, mul_comm (Fintype.card V)] using hs

/-- A strict gap persists at an extreme point with two specified tours.
For an LP optimum, a strict metric can also make the lifted point the
unique LP optimum. The first conclusion needs no optimality hypothesis. -/
theorem lift_gap {d : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ Fintype.card V)
    (r : V) {x c : V → V → ℝ} {ρ : ℝ} (hx : SubtourFeasible x)
    (hh : ∀ v w, ∃ k : ℕ, d * x v w = (k : ℝ))
    (hc : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (π : W → V) (R : W) (y : W → W → ℝ), π R = r ∧ Circles d π R y ∧
        let c₀ := fun i j ↦ c (π i) (π j)
        objective c₀ y = objective c x ∧
        (∀ z ∈ points R, ρ * objective c₀ y < objective c₀ z) ∧
        (IsLPOptimum c x → IsLPOptimum c₀ y ∧
          ∃ (p : W → W → ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
            let c' := fun i j ↦ (n : ℝ) * c₀ i j + p i j
            StrictOptimum c' y ∧ ∀ z ∈ points R, ρ * objective c' y < objective c' z) := by
  obtain ⟨W, hw, ew, π, R, y, hR, h, hobj⟩ := fixed_circles hd hn r hx hh
  let c₀ : W → W → ℝ := fun i j ↦ c (π i) (π j)
  have gap (z) (hz : z ∈ points R) : ρ * objective c₀ y < objective c₀ z := by
    obtain ⟨u, hu, hle⟩ := project_point hn π h.onto R c hs ht hz
    rw [hR] at hu
    rw [show objective c₀ y = objective c x from hobj c hc]
    exact (hgap _ hu).trans_le hle
  refine ⟨W, hw, ew, π, R, y, hR, h, hobj c hc, gap, ?_⟩
  intro hopt
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hy := PairMeanCost.lp_optimum_of_surjective_lift h.onto hs hc ht hopt
    h.extreme.1 (hobj c hc)
  exact ⟨hy, perturb_gap R h.extreme hy (fun _ => hc _) (fun _ _ => hs _ _)
    (fun _ _ _ => ht _ _ _) gap⟩

#print axioms fixed_circles
#print axioms lift_gap

end

end FundamentalMatch
