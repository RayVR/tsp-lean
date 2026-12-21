import EvenComponents
import JointRankLaw

/-!
# Omission average

The mean weight of complement edges stays between `0` and `1`.
The support of this weight stays inside `W`.
Each partition bound holds for this weight.
The use weight plus this weight equals `1`.
-/

namespace RailBridge.Uniform
open Finset

theorem omission_average {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    (g : E → V × V) (X : I → Finset E)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (W : Finset V)
    (hd : ∀ i, (X i)ᶜ ⊆ inside g W)
    (hpart : ∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ i, p i * (((X i)ᶜ.filter fun e => t (g e).1 ≠ t (g e).2).card : ℝ)) :
    let x := Use p fun i => (X i)ᶜ
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ e, x e ≠ 0 → (g e).1 ∈ W ∧ (g e).2 ∈ W) ∧
    (∀ t : V → V, ((W.image t).card : ℝ) ≤ 1 +
      ∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0) ∧
    (∀ e, Use p X e + x e = 1) := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    refine ⟨sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl, ?_⟩
    calc
      x e ≤ ∑ i, p i := sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact hp i]
      _ = 1 := h1
  · intro e hne
    by_contra hW
    apply hne
    exact sum_eq_zero fun i _ => if_neg fun he => hW (mem_inside.mp (hd i he))
  · intro t
    let P : Finset E := univ.filter fun e => t (g e).1 ≠ t (g e).2
    have hsum : (∑ e, if t (g e).1 ≠ t (g e).2 then x e else 0) =
        ∑ i, p i * (((X i)ᶜ.filter fun e => t (g e).1 ≠ t (g e).2).card : ℝ) := by
      dsimp only [x]
      rw [← sum_filter, use_sum]
      refine sum_congr rfl fun i _ => ?_
      have hinter : (X i)ᶜ ∩ P = (X i)ᶜ.filter fun e => t (g e).1 ≠ t (g e).2 := by
        ext e
        simp [P]
      rw [hinter]
    rw [hsum]
    exact hpart t
  · intro e
    dsimp only [x]
    rw [Use, Use, ← sum_add_distrib, ← h1]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : e ∈ X i <;> simp [h]

#print axioms omission_average

end RailBridge.Uniform
