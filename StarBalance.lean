import PriceRays
import LevelSupport

/-!
# A cone of charges at each nonroot star

Fix one marked split. A positive charge on its pair penalizes a small
separation rate. A negative charge on each of the three pairs limits
the rate from above. Each nonnegative combination is admissible.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private theorem ray_sum {j : Fin 4} (hj : j ≠ 0) :
    (2 - 3 * stateDiff 1 j) + (2 - 3 * stateDiff 2 j) + (2 - 3 * stateDiff 3 j) = 0 := by
  fin_cases j <;> first | contradiction | (simp (config := { decide := true }) [stateDiff]; norm_num)

private theorem star_cone (m : Fin 4) (hm : m ≠ 0) (a : Fin 4 → ℝ) (ha : ∀ j, 0 ≤ a j) :
    let F (j s : Fin 4) := if j = 0 then 2 - 3 * stateDiff s m else 3 * stateDiff s j - 2
    let Z (s) := ∑ j, a j * F j s
    PriceBound Z ∧ Z 1 + Z 2 + Z 3 = 0 ∧
      ∀ j, j ≠ 0 → j ≠ m → Z 0 + 2 * Z j = -6 * a j := by
  intro F Z
  have hs : Z 1 + Z 2 + Z 3 = 0 := by
    unfold Z
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_add,← mul_add]
    by_cases hj : j = 0
    · simp [F,hj,ray_sum hm]
    have hh : F j 1 + F j 2 + F j 3 = 0 := by simp only [F,if_neg hj]; linarith [ray_sum hj]
    rw [hh,mul_zero]
  have hj (j : Fin 4) (hj : j ≠ 0) (hne : j ≠ m) : Z 0 + 2 * Z j = -6 * a j := by
    unfold Z
    rw [mul_sum,← sum_add_distrib]
    have he (k : Fin 4) : a k * F k 0 + 2 * (a k * F k j) =
        if k = j then -6 * a k else 0 := by
      by_cases hk : k = 0
      · subst k
        simp [F,stateDiff,hj,hne,hj.symm]
        ring
      by_cases h : k = j
      · subst k
        simp [F,stateDiff,hj]
        ring
      simp [F,stateDiff,hk,hj,h,Ne.symm h]
      ring
    simp_rw [he]
    simp
  have hj' (j : Fin 4) (h : j ≠ 0) (hne : j ≠ m) : Z 0 + 2 * Z j ≤ 0 := by
    rw [hj j h hne]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (ha _)
  refine ⟨⟨hs.le,fun j k h h' hne => ?_⟩,hs,hj⟩
  by_cases he : j = m
  · exact .inr (hj' k h' (he ▸ hne.symm))
  exact .inl (hj' j h he)

variable {E : Type} [DecidableEq E]

/-- The same four generators dominate the initial charge and allow
the dual prices to change within one admissible cone. -/
theorem StarPrice.coordinates {S : Finset E} {C : (E → Bool) → ℝ} (hC : StarPrice S C) :
    ∃ (r : Fin 4 → E) (m : Fin 4) (F : Fin 4 → (E → Bool) → ℝ) (b : Fin 4 → ℝ),
      Function.Injective r ∧ univ.image r = S ∧ m ≠ 0 ∧
      (∀ j, 0 ≤ b j) ∧ (∀ y, C y ≤ ∑ j, b j * F j y) ∧
      (∀ y, Even (∑ d ∈ S, (y d).toNat) →
        F 0 y = 2 - 3 * diff (y (r 0)) (y (r m)) ∧
        ∀ j, j ≠ 0 → F j y = 3 * diff (y (r 0)) (y (r j)) - 2) ∧
      ∀ a : Fin 4 → ℝ, (∀ j, 0 ≤ a j) →
        ∃ Z : Fin 4 → ℝ, PriceBound Z ∧ Z 1 + Z 2 + Z 3 = 0 ∧
          (∀ j, j ≠ 0 → j ≠ m → Z 0 + 2 * Z j = -6 * a j) ∧
          ∀ y, (∑ j, a j * F j y) = Z (cutState (y ∘ r)) := by
  obtain ⟨r,hr,hi,z,hz,hread⟩ := hC
  obtain ⟨m,k,hm,hk,_,a,b,ha,hb,_,h⟩ := hz.rays
  let F (j : Fin 4) (y : E → Bool) := if j = 0 then
    2 - 3 * stateDiff (cutState (y ∘ r)) m else 3 * stateDiff (cutState (y ∘ r)) j - 2
  let B (j : Fin 4) := (if j = 0 then a else 0) + if j = k then b else 0
  refine ⟨r,m,F,B,hr,hi,hm,fun j => by unfold B; split_ifs <;> positivity,?_,?_,?_⟩
  · intro y
    rw [hread]
    simp only [B,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    simpa [F,hk] using h (cutState (y ∘ r))
  · intro y hy
    rw [← hi,sum_image hr.injOn] at hy
    have he (j : Fin 4) (hj : j ≠ 0) :
        stateDiff (cutState (y ∘ r)) j = diff (y (r 0)) (y (r j)) :=
      stateDiff.read (y ∘ r) hy j hj
    exact ⟨by simp [F,he m hm],fun j hj => by simp [F,hj,he j hj]⟩
  intro c hc
  have h' := star_cone m hm c hc
  exact ⟨_,h'.1,h'.2.1,h'.2.2,fun _ => rfl⟩

#print axioms StarPrice.coordinates

end
end RailBridge.Paired
