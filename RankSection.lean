import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme points of a rank section

The set `rankSection` is a closed subset of the unit box.
Thus, `rankSection` is compact.
A linear cost has a minimum on a compact exposed face of `rankSection`.
This face has an extreme point.
That point is also an extreme point of `rankSection`.
-/

namespace RailBridge

open Finset

noncomputable section

variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

/-- The set of vectors in `[0, 1]^E` with fixed fiber sums and lower bounds on each subset. -/
def rankSection (r : Finset E → ℕ) (g : E → J) (m : J → ℕ) : Set (E → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
       (∀ j, (∑ i ∈ univ.filter (fun i => g i = j), x i) = (m j : ℝ)) ∧
       ∀ P, (r P : ℝ) ≤ ∑ i ∈ P, x i}

omit [DecidableEq E] [Fintype J] in
/-- The set `rankSection r g m` is compact. -/
theorem isCompact_rankSection (r : Finset E → ℕ) (g : E → J) (m : J → ℕ) :
    IsCompact (rankSection r g m) := by
  have hclosed : IsClosed (rankSection r g m) := by
    unfold rankSection
    simp only [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i =>
        IsClosed.inter (isClosed_le continuous_const (continuous_apply i))
          (isClosed_le (continuous_apply i) continuous_const)
    · exact isClosed_iInter fun j =>
        isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    · exact isClosed_iInter fun P =>
        isClosed_le continuous_const (continuous_finset_sum _ fun i _ => continuous_apply i)
  refine (isCompact_Icc (a := (0 : E → ℝ)) (b := fun _ => 1)).of_isClosed_subset hclosed ?_
  intro x hx
  exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩

omit [DecidableEq E] [Fintype J] in
/-- An extreme point of `rankSection r g m` has a linear cost that is less than or equal to the cost of `x`. -/
theorem extreme_rank_min (r : Finset E → ℕ) (g : E → J) (m : J → ℕ)
    (w x : E → ℝ) (hx : x ∈ rankSection r g m) :
    ∃ y ∈ Set.extremePoints ℝ (rankSection r g m), ∑ e, y e * w e ≤ ∑ e, x e * w e := by
  let K := rankSection r g m
  have hK : IsCompact K := isCompact_rankSection r g m
  let f : (E → ℝ) →L[ℝ] ℝ :=
    { toFun := fun y => -∑ e, y e * w e
      map_add' := by
        intro u v
        simp [add_mul, sum_add_distrib, add_comm]
      map_smul' := by
        intro a u
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_neg]
      cont := Continuous.neg (continuous_finset_sum _ fun e _ =>
        (continuous_apply e).mul continuous_const) }
  have he : IsExposed ℝ K {y ∈ K | ∀ z ∈ K, f z ≤ f y} := fun _ => ⟨f, rfl⟩
  obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ f.continuous.continuousOn
  obtain ⟨y, hy⟩ := (he.isCompact hK).extremePoints_nonempty ⟨u, hu, hmax⟩
  exact ⟨y, he.isExtreme.extremePoints_subset_extremePoints hy, neg_le_neg_iff.mp (hy.1.2 x hx)⟩

#print axioms isCompact_rankSection
#print axioms extreme_rank_min

end

end RailBridge
