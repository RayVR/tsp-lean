import AffineAverage
import HammingCuts
import FourThirds

/-!
# A comparison of two lengths on one binary space

For the general conjecture, replace an arbitrary group seminorm by a
weighted Hamming length. Each step costs at most its old mean price.
The target must retain three quarters of its length.
-/

namespace RailBridge.Transport
open Finset FractionalCuts TSPRealTours
noncomputable section
local notation "𝔽" => ZMod 2

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {ρ : ℝ}

/-- For one subtour point, the price test on arbitrary lengths is exact. -/
theorem point_iff_length (hρ : 0 ≤ ρ) (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x) :
    (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x) ↔
    ∀ L : AddGroupSeminorm (Option V × V → 𝔽),
      L (target r) ≤ ρ * objective (distance L (block V)) x := by
  constructor
  · intro h L
    obtain ⟨l,hl,hc⟩ := h _ (distance_symm L (block V)) (distance_self _ _)
      (distance_nonneg _ _) (distance_triangle _ _)
    exact (mean_tour (demand_zero r) L (block V) hl).trans hc
  intro h c hs hz hn ht
  apply (tour_iff_lengths r hs hz hn ht _).mpr
  intro L hL
  exact (h L).trans (mul_le_mul_of_nonneg_left (HalfCuts.objective_mono hx hL.mean) hρ)

/-- One comparison for each seminorm. This formulation has no tour or subtour point. -/
def Comparison (r : V) (ρ : ℝ) : Prop :=
  ∀ L : AddGroupSeminorm (Option V × V → 𝔽),
    ∃ H : AddGroupSeminorm (Option V × V → 𝔽), Hamming H ∧
      Short (distance L (block V)) H (block V) ∧ L (target r) ≤ ρ * H (target r)

/-- The comparison is exact at each size and each nonnegative factor. -/
theorem comparison_iff (hρ : 0 ≤ ρ) (r : V) :
    Comparison r ρ ↔
    ∀ x, SubtourFeasible x →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ ρ * objective c x := by
  constructor
  · intro h x hx
    apply (point_iff_length hρ r hx).mpr
    intro L
    obtain ⟨H,hh,hs,he⟩ := h L
    exact he.trans (mul_le_mul_of_nonneg_left (hh.bound r hs (demand_zero r) hx) hρ)
  intro h L
  obtain ⟨H,x,hh,hs,hx,he⟩ := exact_hamming r (distance_symm L (block V))
    (distance_self _ _) (distance_nonneg _ _) (distance_triangle _ _)
  exact ⟨H,hh,hs,by rw [he]; exact (point_iff_length hρ r hx).mp (h x hx) L⟩

#print axioms point_iff_length
#print axioms comparison_iff

end
end RailBridge.Transport

namespace SymmetricLimits
open RailBridge.Transport FractionalCuts

/-- The only unknown is the change of seminorm on the specified binary space. -/
theorem four_thirds_iff_hamming :
    FourThirdsBound ↔
    ∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ r : V, Comparison r (4/3) := by
  rw [four_thirds_iff_anchored]
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hn => forall_congr' fun r => ?_
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (comparison_iff (by norm_num) r).symm

theorem half_integral_iff_mean_length :
    HalfIntegralBound ↔
    ∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
        (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
        ∀ L : AddGroupSeminorm (Option V × V → ZMod 2),
          L (target r) ≤ 4 / 3 * objective (distance L (block V)) x := by
  rw [half_integral_iff_anchored]
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hn => forall_congr' fun r => forall_congr' fun _ =>
      forall_congr' fun hx => forall_congr' fun _ => ?_
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact point_iff_length (by norm_num) r hx

#print axioms four_thirds_iff_hamming
#print axioms half_integral_iff_mean_length

end SymmetricLimits
