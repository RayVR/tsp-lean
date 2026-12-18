import HeightIntegral

/-!
# Integer differences from one shift

After one shift on the unit interval, the differences satisfy the same integer bounds. The average of each shifted floor is the input value.
-/

namespace FractionalCuts
open Finset MeasureTheory
noncomputable section

theorem shift_diff {a b : ℝ} {c : ℤ} (h : a - b ≤ (c : ℝ)) (t : ℝ) :
    ⌊a + t⌋ - ⌊b + t⌋ ≤ c := by
  rw [sub_le_iff_le_add, ← Int.floor_intCast_add]
  exact Int.floor_mono (by linarith)

theorem unit_constant (c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Set.Ico 0 1) ∧
      (∫ _ in Set.Ico (0:ℝ) 1, c) = c := by
  constructor
  · exact integrableOn_const.mpr (Or.inr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
  rw [setIntegral_const,Real.volume_real_Ico]
  norm_num

theorem shifted_floor_mean (x : ℝ) :
    IntegrableOn (fun t : ℝ => (⌊x + t⌋ : ℝ)) (Set.Ico 0 1) ∧
      (∫ t in Set.Ico (0:ℝ) 1, (⌊x + t⌋ : ℝ)) = x := by
  let a := (⌊x⌋ : ℝ) + 1 - x
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : a ≤ 1 := by unfold a; linarith
  have hs := step_integral a 1 ha hb le_rfl
  have hc := unit_constant ⌊x⌋
  have he : Set.EqOn (fun t : ℝ => (⌊x + t⌋ : ℝ))
      (fun t => (⌊x⌋ : ℝ) + if a ≤ t ∧ t < 1 then 1 else 0) (Set.Ico 0 1) := by
    intro t ht
    obtain ⟨ht0,ht1⟩ := ht
    dsimp
    by_cases h : a ≤ t
    · rw [if_pos ⟨h,ht1⟩,show ⌊x+t⌋ = ⌊x⌋ + 1 by
        rw [Int.floor_eq_iff,Int.cast_add,Int.cast_one]
        dsimp [a] at h
        constructor <;> linarith]
      push_cast
      rfl
    rw [if_neg (fun ht => h ht.1),add_zero,show ⌊x+t⌋ = ⌊x⌋ by
      rw [Int.floor_eq_iff]
      dsimp [a] at h
      constructor <;> linarith]
  refine ⟨(integrableOn_congr_fun he measurableSet_Ico).mpr (hc.1.add hs.1),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico he, integral_add hc.1 hs.1,
    hc.2,hs.2]
  unfold a
  ring

#print axioms shift_diff
#print axioms shifted_floor_mean
end
end FractionalCuts
