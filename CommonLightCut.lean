import SquareWeights

/-!
# Weight on a set in all small cuts

The cuts below five quarters can share a set of edges.
One unit on those edges increases the sum of four times the initial weights to five or more.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I]
  (d : I → V × V) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)

include ha in
/-- A weight `b` on `J` in proportion to `a` gives each cut a total weight of `5` or more. -/
theorem common_light_cut (J : Finset I) (hJ : (3:ℝ)/8 ≤ ∑ i ∈ J, a i)
    (h1 : ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
      1 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0)
    (hweak : ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
      (∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) < 5/4 →
      ∀ i ∈ J, g (d i).1 ≠ g (d i).2) :
    ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i, b i) = 1 ∧ (∀ i, 3 * b i ≤ 8 * a i) ∧
      ∀ g : V → Bool, (∃ u v, g u ≠ g v) →
        5 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then 4 * a i + b i else 0 := by
  let s : ℝ := ∑ i ∈ J, a i
  have hs : 0 < s := by linarith
  let b : I → ℝ := fun i => if i ∈ J then a i / s else 0
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    dsimp only [b]
    split_ifs
    · exact div_nonneg (ha i) hs.le
    · exact le_rfl
  have hsum : ∑ i, b i = 1 := by
    simp only [b, sum_ite_mem, univ_inter, ← sum_div]
    exact div_self hs.ne'
  refine ⟨b, hb0, hsum, fun i => ?_, fun g hg => ?_⟩
  · dsimp only [b]
    split_ifs
    · rw [mul_div_assoc', div_le_iff₀ hs]
      nlinarith [ha i]
    · linarith [ha i]
  · have hsplit :
        (∑ i, if g (d i).1 ≠ g (d i).2 then 4 * a i + b i else 0) =
          4 * (∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) +
            ∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    by_cases hlt : (∑ i, if g (d i).1 ≠ g (d i).2 then a i else 0) < 5/4
    · have hcross := hweak g hg hlt
      have hbcut : (∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0) = 1 := by
        rw [← hsum]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ J
        · simp [hcross i hi]
        · simp [b, hi]
      linarith [h1 g hg]
    · have hbnonneg : 0 ≤ ∑ i, if g (d i).1 ≠ g (d i).2 then b i else 0 :=
        sum_nonneg fun i _ => by split_ifs <;> [exact hb0 i; exact le_rfl]
      linarith

#print axioms common_light_cut

end RailBridge
