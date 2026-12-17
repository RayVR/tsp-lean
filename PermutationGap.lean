import PositionPrice
import TwinRestriction
import TwinOrderedPrice

/-!
# A gap on the space of permutations

A linear test has value one on the constant function one.
It gives a nonnegative value to the square of each sum of functions with small support.
Its cost is less than the cost of each permutation.
-/

namespace DoubleOrder
open XorTour XorCharacters XorExpansion TripleMetric EquivariantPSD
open Equiv EvenMoves Finset
noncomputable section

variable {n k : ℕ} [NeZero n] [LinearOrder (City (Point n))]

abbrev Label (n : ℕ) := City (Point n) × Bool
abbrev Position (n : ℕ) := Slot n × Bool

/-- The price of the cyclic order on the occupied positions. -/
def price (c : Label n → Label n → ℝ) (σ : Label n ≃ Position n) : ℝ :=
  ∑ u, ∑ v, c u v * OrderedCycle.x (fun _ : Unit => TwinOrder.key index σ) u v ()

/-- One metric and one linear functional work for all square tests with the stated support. -/
theorem permutation_gap (hk : 1 ≤ k) (hsize : 2^65*(8*(4*(2*k)*5365)) ≤ n) :
    Fintype.card (Label n) = 41772*n ∧
    4*(2*k) + 1 ≤ Fintype.card (Label n) ∧
    ∃ (c : Label n → Label n → ℝ) (ν : ((Label n ≃ Position n) → ℝ) →ₗ[ℝ] ℝ)
      (W : Submodule ℝ ((Label n ≃ Position n) → ℝ)),
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 0 < c u v) ∧
      (∀ u v, c u v = c v u) ∧ (∀ u v w, c u w ≤ c u v + c v w) ∧
      (∀ σ, (1+1/2005056) * (62658*(n:ℝ)) ≤ price c σ) ∧
      ν (price c) = 62658*(n:ℝ) ∧ ν 1 = 1 ∧
      (∀ f ∈ W, 0 ≤ ν (f ^ 2)) ∧
      ∀ S : Finset (Label n), S.card ≤ 4*(2*k) → ∀ f : (Label n ≃ Position n) → ℝ,
        (∀ g ∈ stabilizer S, ∀ σ, f (relabel _ _ g σ) = f σ) → f ∈ W := by
  let d := 4*(2*k)*5365
  have hd : 2*5365 ≤ d := by unfold d; omega
  obtain ⟨P,b,μ,hweight,hmin,hn,hpos,hz⟩ := parity_gap (by omega : 3 ≤ d) hsize
  have hcard : Fintype.card (Label n) = 41772*n := by
    rw [Fintype.card_prod,city_count,Fintype.card_bool]
    ring
  have hv : 2 ≤ Fintype.card (City (Point n)) := by
    rw [city_count]
    have := NeZero.pos n
    omega
  let c := cost (allowed P b)
  let p := fun ω => prodCongr (placement P b ω) (Equiv.refl Bool)
  let φ := LinearMap.funLeft ℝ ℝ p
  let ν := μ.comp φ
  let W := (degreeSpace d).comap φ
  obtain ⟨hdiag,hpositive,hsym,htri⟩ :=
    TwinOrder.lift_metric c (cost_nonneg _) (cost_symm _) (cost_triangle _)
  refine ⟨hcard,by omega,TwinOrder.lift c,ν,W,hdiag,hpositive,hsym,htri,?_,?_,hn,?_,?_⟩
  · intro σ
    have h := TwinOrder.price_lower hv index index_injective σ c (cost_diag _)
      (cost_nonneg _) (cost_symm _) (cost_triangle _)
      ((Fintype.card (City (Point n)) : ℝ) + n/32)
      (fun _ _ ht => triple_tour_lower P b (fun ω => hweight.trans (hmin ω)) ht)
    rw [city_count] at h
    push_cast at h
    unfold price
    exact le_trans (by linarith) h
  · have heq : φ (price (TwinOrder.lift c)) =
        (2 * (Fintype.card (City (Point n)) : ℝ)) • (1 : (Var n → Bool) → ℝ) +
          fun ω => ∑ u, ∑ v, c u v *
            OrderedCycle.x (fun _ : Unit => index ∘ placement P b ω) u v () := by
      funext ω
      simp only [φ,LinearMap.funLeft_apply,p,price,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
        smul_eq_mul,mul_one]
      exact TwinOrder.ordered_price hv _ _ index_injective c (cost_diag _)
    change μ (φ (price (TwinOrder.lift c))) = _
    rw [heq,map_add,map_smul,hn,smul_eq_mul]
    have h := placement_price P b μ hn hz hd
    dsimp only [c]
    rw [h,city_count]
    push_cast
    ring
  · intro f hf
    exact hpos (φ f) hf
  · intro S hs f hf
    exact twin_restriction degreeSystem 5365 (2*k) (placement P b) (placement_degree P b)
      S hs f hf

#print axioms permutation_gap
end
end DoubleOrder
