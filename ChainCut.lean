import ChainDegree
import ChainJoint
import ChainSide

/-!
Each side has three terminals and a set of free chains.
After conditioning on a small number of edges, the two sides together satisfy all cut constraints.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {τ : V → V} {p d : ℕ}

/-- A single conditional matrix satisfies the two bounds for the selected side. -/
theorem conditional_side (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hp : 11*d+12 ≤ p)
    (S : Finset (V × V)) (hb : S.card ≤ d) (hpos : 0 < sideMoment τ p S)
    (g : V → Bool) (hnc : ∃ u v, g u ≠ g v) :
    let X := fun u v => sideMoment τ p (insert (u,v) S) / sideMoment τ p S
    let Y := ((univ.filter (fun v => g v ≠ g (τ v))).card : ℝ) +
      ∑ u, ∑ v ∈ univ.filter (fun v => g u ≠ g v), X u v
    2 ≤ Y ∧ ((∃ c, ∀ u ∈ tips τ univ, g u = c) → 4 ≤ Y) := by
  intro X Y
  have hn (u v) : 0 ≤ X u v := by
    have := card_insert_le (u,v) S
    exact div_nonneg (sideMoment_nonneg hτ ht hV (by omega)) hpos.le
  have hs : Valid τ S := by
    by_contra h
    exact hpos.ne' (sideMoment_invalid _ h)
  have hnum := (hs.budget hτ ht hV).1
  refine side_cut_bounds hτ hs ht (hs.counts hτ) (by omega) hn ?_ ?_ ?_
    (entry_bound hτ ht hV (by omega) hs) ?_ g hnc
  · intro u v
    dsimp only [X]
    rw [sideMoment_swap τ p _ u v]
  · intro u
    dsimp only [X]
    simp only [div_eq_mul_inv,← sum_mul,sideMoment_degree hτ ht hV
      (show 2*(S.card+1) ≤ p by omega)]
    exact mul_inv_cancel₀ hpos.ne'
  · intro e he
    dsimp only [X]
    rw [Prod.mk.eta, insert_eq_of_mem he,div_self hpos.ne']
  · intro u hu v hv h
    dsimp only [X]
    rw [entry_zero hτ hs p u hu v hv h,zero_div]

/-- The two conditional matrices and the fixed links give a cut value of two or more. -/
theorem conditional_subtour (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hp : 11*d+12 ≤ p)
    (S : Bool → Finset (V × V)) (hb : ∀ z, (S z).card ≤ d)
    (hpos : ∀ z, 0 < sideMoment τ p (S z)) (f : Bool × V → Bool) (hf : ∃ a b, f a ≠ f b) :
    let X := fun z u v => sideMoment τ p (insert (u,v) (S z)) / sideMoment τ p (S z)
    2 ≤ (1/2:ℝ) * ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), combined τ X u v := by
  intro X
  have hn (z u v) : 0 ≤ X z u v := by
    have := card_insert_le (u,v) (S z)
    exact div_nonneg (sideMoment_nonneg hτ ht hV (by have := hb z; omega)) (hpos z).le
  apply half_combined_cut_sum_ge_two ht hn _ f hf
  intro z
  exact conditional_side hτ ht hV hp (S z) (hb z) (hpos z)

#print axioms conditional_side
#print axioms conditional_subtour

end TerminalChains
