import ChangeTriangle
import ThreeTreeFlow

/-!
# A single list of subsets for prices on a contracted graph

Three disjoint spanning trees after contraction of K give a list
independent of all edge prices. With zero prices on K the mean cost
is at most eleven eighteenths of the total. The estimate permits
positive prices on K as well.
-/

namespace RailBridge.Chords

open Finset Paired Pairs
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {U : I → I × Bool → 𝔽} {w : I × Bool → ℝ}
variable {K : Finset (I × Bool)}

/-- One binary flow with two connected colors suffices after contraction.
Charge K once for each edge that a color lacks. -/
theorem shared_change_bound (hr : Single R) (hU : Columns R U)
    {x : I × Bool → 𝔽} (hx : balanced R x)
    (hc : ∀ b, Connected (edge R) (color (fun p => decide (x p = 1)) b ∪ K))
    (hw : ∀ p, 0 ≤ w p) :
    cheaper R U w univ + cheaper R U w (changes R x) + cheaper R U w (changes R x)ᶜ ≤
      3 / 2 * (∑ p, w p) + fee (edge R) w ∅ + 2 * (∑ p ∈ K, w p) := by
  linarith only [change_triangle hr hU hw hx,cheaper_mean hr hU hx w,
    shared_color_bound hr.connected hc w]

/-- The subset D is fixed before the choice of prices. If K has at most
one sixteenth of the total price, the sum does not exceed twice the total. -/
theorem three_tree_price (hr : Single R) (hU : Columns R U)
    (hd : TripleDensity (edge R) K) :
    ∃ D : Finset I, ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
      6 * (cheaper R U w univ + cheaper R U w D + cheaper R U w Dᶜ) ≤
        11 * (∑ p, w p) + 16 * (∑ p ∈ K, w p) := by
  obtain ⟨x,hx,hc⟩ := triple_density_flow hr.connected hd
  refine ⟨changes R x, fun w hw => ?_⟩
  linarith only [shared_change_bound hr hU (flow_balanced hx) hc hw,
    triple_density_tree hr.connected hd hw]

/-- No parallel pairs or conditions on the local passages are necessary. -/
theorem six_cut_price (hr : Single R) (hU : Columns R U)
    (h6 : ∀ f : I → Bool, (∃ a b, f a ≠ f b) →
      (∀ p ∈ K, f p.1 = f (R p).1) →
      6 ≤ (univ.filter fun p => f p.1 ≠ f (R p).1).card) :
    ∃ D : Finset I, ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → (∀ p ∈ K, w p = 0) →
      (cheaper R U w univ + cheaper R U w D + cheaper R U w Dᶜ) / 3 ≤
        11 / 18 * ∑ p, w p := by
  obtain ⟨D,hD⟩ := three_tree_price hr hU (K := K) (triple_density_of_six h6)
  refine ⟨D,fun w hw hz => ?_⟩
  have h := hD w hw
  rw [sum_eq_zero hz] at h
  linarith only [h]

#print axioms shared_change_bound
#print axioms three_tree_price
#print axioms six_cut_price

end
end RailBridge.Chords
