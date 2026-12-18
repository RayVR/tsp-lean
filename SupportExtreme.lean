import MetricDetours
import SubtourVertex
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme points for the support triangle test

Keep all zero edges and all tight cuts of the initial point.
A minimum on this face has an extreme representative.
The support of that representative can only decrease.
-/

namespace FractionalCuts
open Finset TourHull CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A linear cost can decrease to an extreme point without new edges or loss of tight cuts. -/
theorem extreme_on_support {x : V → V → ℝ} (hx : SubtourFeasible x) (c : V → V → ℝ) :
    ∃ y ∈ Set.extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y},
      objective c y ≤ objective c x ∧
      (∀ i j, 0 < y i j → 0 < x i j) ∧
      ∀ S : Finset V, cutWeight x S = 2 → cutWeight y S = 2 := by
  let K := {y : V → V → ℝ | SubtourFeasible y}
  let F := {y ∈ K | (∀ i j, x i j = 0 → y i j = 0) ∧
    ∀ S : Finset V, cutWeight x S = 2 → cutWeight y S = 2}
  have hF : x ∈ F := ⟨hx, fun _ _ => id, fun _ => id⟩
  have hc : IsCompact F := by
    have he : F = K ∩ (⋂ i, ⋂ j, ⋂ (_ : x i j = 0), {y | y i j = 0}) ∩
        (⋂ S, ⋂ (_ : cutWeight x S = 2), {y | cutWeight y S = 2}) := by
      ext y
      simp only [F, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, and_assoc]
    rw [he]
    refine (isCompact_subtourFeasible.inter_right ?_).inter_right ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_eq (by unfold cutWeight crossWeight; fun_prop) continuous_const
  have hf : IsExtreme ℝ K F := by
    refine ⟨fun _ h => h.1, ?_⟩
    rintro u hu v hv _ hz ⟨a, b, ha, hb, hab, rfl⟩
    have hzero (i j) (h : x i j = 0) : u i j = 0 ∧ v i j = 0 := by
      have hsum := hz.2.1 i j h
      change a * u i j + b * v i j = 0 at hsum
      have he := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hu.nonneg i j))
        (mul_nonneg hb.le (hv.nonneg i j))).mp hsum
      exact ⟨(mul_eq_zero.mp he.1).resolve_left ha.ne',
        (mul_eq_zero.mp he.2).resolve_left hb.ne'⟩
    have ht (S : Finset V) (h : cutWeight x S = 2) :
        cutWeight u S = 2 ∧ cutWeight v S = 2 := by
      have hne : S.Nonempty := by
        by_contra he
        simp [not_nonempty_iff_eq_empty.mp he, cutWeight, crossWeight] at h
      have hproper : S ≠ univ := by
        rintro rfl
        simp [cutWeight, crossWeight] at h
      have hsum := hz.2.2 S h
      have hid : a * (cutWeight u S - 2) + b * (cutWeight v S - 2) = 0 := by
        have hlin : cutWeight (a • u + b • v) S = a * cutWeight u S + b * cutWeight v S := by
          simp [cutWeight, crossWeight, mul_sum, sum_add_distrib]
        rw [hlin] at hsum
        linear_combination hsum - 2 * hab
      have he := (add_eq_zero_iff_of_nonneg
        (mul_nonneg ha.le (sub_nonneg.mpr (hu.subtour S hne hproper)))
        (mul_nonneg hb.le (sub_nonneg.mpr (hv.subtour S hne hproper)))).mp hid
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp he.1).resolve_left ha.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp he.2).resolve_left hb.ne')⟩
    exact ⟨⟨hu, fun i j h => (hzero i j h).1, fun S h => (ht S h).1⟩,
      ⟨hv, fun i j h => (hzero i j h).2, fun S h => (ht S h).2⟩⟩
  let f : (V → V → ℝ) →L[ℝ] ℝ :=
    { toFun := fun y => -objective c y
      map_add' := by
        intro u v
        simp [objective, mul_add, sum_add_distrib, add_comm]
      map_smul' := by
        intro a u
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, objective]
        simp only [mul_left_comm a, mul_neg, mul_sum]
      cont := by unfold objective; fun_prop }
  have he : IsExposed ℝ F {y ∈ F | ∀ z ∈ F, f z ≤ f y} := fun _ => ⟨f, rfl⟩
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn ⟨x, hF⟩ f.continuous.continuousOn
  obtain ⟨y, hy⟩ := (he.isCompact hc).extremePoints_nonempty ⟨w, hw, hmax⟩
  refine ⟨y, (hf.trans he.isExtreme).extremePoints_subset_extremePoints hy,
    neg_le_neg_iff.mp (hy.1.2 x hF), ?_, hy.1.1.2.2⟩
  intro i j h
  exact lt_of_le_of_ne (hx.nonneg i j) fun h0 =>
    h.ne (hy.1.1.2.1 i j h0.symm).symm

/-- For a common factor, the signed support test only needs extreme inputs.
No sign restriction on the cost or the factor is necessary. -/
theorem support_extreme_suffices (r : V) (ρ : ℝ)
    (h : ∀ y ∈ Set.extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y},
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∀ v a b, a ≠ b → 0 < y v a → 0 < y v b → c a b ≤ c v a + c v b) →
          ∃ z ∈ points r, objective c z ≤ ρ * objective c y)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ v a b, a ≠ b → 0 < x v a → 0 < x v b → c a b ≤ c v a + c v b) →
        ∃ z ∈ points r, objective c z ≤ ρ * objective c x := by
  intro c hc ht
  obtain ⟨y, hy, hle, hs, _⟩ := extreme_on_support hx (fun i j => ρ * c i j)
  rw [objective_mul, objective_mul] at hle
  obtain ⟨z, hz, hcost⟩ := h y hy c hc fun v a b hab ha hb =>
    ht v a b hab (hs _ _ ha) (hs _ _ hb)
  exact ⟨z, hz, hcost.trans hle⟩

#print axioms support_extreme_suffices
#print axioms extreme_on_support

end
end FractionalCuts
