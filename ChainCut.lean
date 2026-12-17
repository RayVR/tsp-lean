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
  intro z g
  have hs : Valid τ (S z) := by
    by_contra h
    exact (hpos z).ne' (sideMoment_invalid _ h)
  have hsize := hb z
  have hnum := (hs.budget hτ ht hV).1
  refine side_cut_bounds hτ hs ht (hs.counts hτ) (by omega) (hn z) ?_ ?_ ?_
    (entry_bound hτ ht hV (by omega) hs) ?_ g
  · intro u v
    dsimp only [X]
    rw [sideMoment_swap τ p _ u v]
  · intro u
    dsimp only [X]
    simp only [div_eq_mul_inv,← sum_mul,sideMoment_degree hτ ht hV
      (show 2*((S z).card+1) ≤ p by omega)]
    exact mul_inv_cancel₀ (hpos z).ne'
  · intro e he
    dsimp only [X]
    rw [Prod.mk.eta, insert_eq_of_mem he,div_self (hpos z).ne']
  · intro u hu v hv h
    dsimp only [X]
    rw [entry_zero hτ hs p u hu v hv h,zero_div]

#print axioms conditional_subtour

end TerminalChains
