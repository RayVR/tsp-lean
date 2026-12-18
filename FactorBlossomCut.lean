import FactorCut

/-!
# Cuts with the two slots on the same side

The blossom expression gives a lower bound for the cut weight.
-/

namespace FactorGadget
open Finset FractionalCuts CutObjectives
noncomputable section

theorem blossom_cut_le {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (S : Finset (V × Option V))
    (he : ∀ a, slot0 a ∈ S ↔ slot1 a ∈ S) :
    (∑ a, ∑ b, ((1 - x a b) * delta S (port a b) (port b a) +
      x a b * |delta (univ.filter fun i => slot0 i ∈ S) a b -
        delta S (port a b) (port b a)|)) ≤ cutWeight (lift x) S := by
  let d := fun a b => delta S (port a b) (port b a)
  let f := fun a b => x a b * delta S (slot0 a) (port a b)
  have hslot (a b : V) : delta S (slot1 a) (port a b) =
      delta S (slot0 a) (port a b) := by
    by_cases h : slot0 a ∈ S <;> simp [delta,h,← he a]
  have hsum : (∑ a, ∑ b, f b a) = ∑ a, ∑ b, f a b := sum_comm
  have heq : cutWeight (lift x) S =
      ∑ a, ∑ b, (f a b + f b a + (1 - x a b) * d a b) := by
    rw [cutWeight_lift]
    simp_rw [hslot]
    simp only [sum_add_distrib]
    rw [hsum]
  rw [heq]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  unfold f d
  rw [hx.symm b a, add_comm ((_ - _) * _), ← mul_add]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (hx.nonneg _ _)) _
  by_cases ha : slot0 a ∈ S <;> by_cases hb : slot0 b ∈ S <;>
    by_cases hp : port a b ∈ S <;> by_cases hq : port b a ∈ S <;>
    simp [delta,ha,hb,hp,hq]

#print axioms blossom_cut_le
end
end FactorGadget
