import FractionalCuts
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
# Perfect matching matrices at degree two

Each selected edge of a perfect matching has weight two.
This scale gives an odd cut the same lower bound as a tour cut.
-/

namespace OddMatching
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V]

structure Atom (x : V → V → ℝ) : Prop where
  symm : ∀ u v, x u v = x v u
  diag : ∀ v, x v v = 0
  row : ∀ v, ∑ w, x v w = 2
  entries : ∀ u v, x u v = 0 ∨ x u v = 2

def Mixture (x : V → V → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (M : I → V → V → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Atom (M i)) ∧
    ∀ a b, (∑ i, p i * M i a b) = x a b

variable [DecidableEq V]

structure Point (x : V → V → ℝ) : Prop where
  symm : ∀ u v, x u v = x v u
  diag : ∀ v, x v v = 0
  nonneg : ∀ u v, 0 ≤ x u v
  row : ∀ v, ∑ w, x v w = 2
  odd : ∀ S : Finset V, Odd S.card → 2 ≤ cutWeight x S

theorem of_subtour {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hn : Even (Fintype.card V)) : Point x := by
  refine ⟨hx.symm,hx.diag_zero,hx.nonneg,hx.row_sum,fun S hs => hx.subtour S ?_ ?_⟩
  · exact card_pos.mp hs.pos
  · rintro rfl
    rw [card_univ] at hs
    exact (Nat.not_even_iff_odd.mpr hs) hn

end
end OddMatching
