import RecolorGain

/-!
# The cost to change both colors

Subtract the minimum repair cost of a coloring from the minimum
tree cost. This difference satisfies the triangle inequality for
symmetric difference. The same bound holds after any contraction.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {W E : Type} [Fintype E] [DecidableEq E] {G : E → W × W} {w : E → ℝ}

private theorem cross_fee (hall : Connected G univ) (A B : Finset E) :
    fee G w A + fee G w B ≤ fee G w (A ∩ B) + fee G w (A ∪ B) := by
  have hh := fee_union (w := w) hall (A ∩ B) A B inter_subset_left
  rwa [union_eq_right.mpr inter_subset_right,add_comm (fee G w B)] at hh

/-- A repair of one coloring and a repair of another cost at most
one tree and one repair of the difference. The set K is free. -/
theorem repair_triangle (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (K : Finset E) (x y : E → Bool) :
    (∑ b, fee G w (color x b ∪ K)) + (∑ b, fee G w (color y b ∪ K)) ≤
      fee G w K + ∑ b, fee G w (color (fun e => x e ^^ y e) b ∪ K) := by
  let A := color x true ∪ K
  let B := color y false ∪ K
  let C := color x false ∪ K
  let D := color y true ∪ K
  have h₁ := cross_fee (w := w) hall A B
  have h₂ := cross_fee (w := w) hall C D
  have h₃ := cross_fee (w := w) hall (A ∩ B) (C ∩ D)
  have h₄ := cross_fee (w := w) hall (A ∪ B) (C ∪ D)
  have he : (A ∩ B) ∩ (C ∩ D) = K ∧
      (A ∩ B) ∪ (C ∩ D) = color (fun e => x e ^^ y e) true ∪ K ∧
      (A ∪ B) ∩ (C ∪ D) = color (fun e => x e ^^ y e) false ∪ K ∧
      (A ∪ B) ∪ (C ∪ D) = univ := by
    refine ⟨?_,?_,?_,?_⟩ <;> ext e <;> cases hx : x e <;> cases hy : y e <;>
      simp [A,B,C,D,color,hx,hy]
  rw [he.1,he.2.1] at h₃
  rw [he.2.2.1,he.2.2.2,fee_zero hall hw] at h₄
  simp only [Fintype.sum_bool]
  dsimp only [A,B,C,D] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

/-- The change in the minimum repair price is bounded in both
directions. Either coloring can serve as the change. -/
theorem repair_distance (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (K : Finset E) (x y : E → Bool) :
    (∑ b, fee G w (color (fun e => x e ^^ y e) b ∪ K)) +
      |(∑ b, fee G w (color x b ∪ K)) - ∑ b, fee G w (color y b ∪ K)| ≤ fee G w K := by
  let z (e) := x e ^^ y e
  have hx := repair_triangle hall hw K z x
  have hy := repair_triangle hall hw K z y
  have hzx : (fun e => z e ^^ x e) = y := by
    funext e
    unfold z
    cases x e <;> cases y e <;> rfl
  have hzy : (fun e => z e ^^ y e) = x := by
    funext e
    unfold z
    cases x e <;> cases y e <;> rfl
  rw [hzx] at hx
  rw [hzy] at hy
  rw [add_comm,← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by unfold z at hy; linarith only [hy],by unfold z at hx; linarith only [hx]⟩

/-- At each level the new deficit and the absolute difference
of the two initial deficits fit the same tree count. -/
theorem rank_distance (hall : Connected G univ) (P : Finset E) (x y : E → Bool) :
    (∑ b, (repairRank G (color (fun e => x e ^^ y e) b) P : ℝ)) +
      |(∑ b, (repairRank G (color x b) P : ℝ)) -
        ∑ b, (repairRank G (color y b) P : ℝ)| ≤ repairRank G ∅ P := by
  simp only [repairRank_eq_fee hall,empty_union]
  exact repair_distance hall (fun _ => le_of_lt zero_lt_one) Pᶜ x y

#print axioms repair_triangle
#print axioms repair_distance
#print axioms rank_distance

end
end RailBridge.Paired
