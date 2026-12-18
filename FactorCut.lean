import FactorGadget

/-!
# A cut between two slots

A cut that separates two slots of one vertex has weight two or more.
-/

namespace FactorGadget
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private def pay (x : V → V → ℝ) (S : Finset (V × Option V)) (a b : V) : ℝ :=
  x a b * delta S (slot0 a) (port a b) +
  x a b * delta S (slot1 a) (port a b) +
  (1 - x a b) * delta S (port a b) (port b a)

theorem slots_cut (hx : SubtourFeasible x) (h1 : ∀ a b, x a b ≤ 1)
    (S : Finset (V × Option V)) (v : V) (hv : ¬ (slot0 v ∈ S ↔ slot1 v ∈ S)) :
    2 ≤ cutWeight (lift x) S := by
  have hd : delta S (slot0 v) (slot1 v) = 1 := by
    by_cases h : slot0 v ∈ S <;> simp [delta,h] at hv ⊢ <;> simp [hv]
  have hrow (a b : V) : x a b * delta S (slot0 a) (slot1 a) ≤ pay x S a b := by
    have h := delta_triangle S (slot0 a) (port a b) (slot1 a)
    rw [delta_symm S (port a b) (slot1 a)] at h
    unfold pay
    apply (mul_le_mul_of_nonneg_left h (hx.nonneg a b)).trans
    rw [mul_add]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h1 a b)) (delta_nonneg _ _ _))
  rw [cutWeight_lift]
  change 2 ≤ ∑ a, ∑ b, pay x S a b
  calc
    2 = ∑ b, x v b * delta S (slot0 v) (slot1 v) := by simp [hd,hx.row_sum]
    _ ≤ ∑ b, pay x S v b := sum_le_sum fun b _ => hrow v b
    _ ≤ _ := single_le_sum (f := fun a => ∑ b, pay x S a b)
      (fun a _ => sum_nonneg fun b _ =>
        (mul_nonneg (hx.nonneg a b) (delta_nonneg _ _ _)).trans (hrow a b)) (mem_univ v)

#print axioms slots_cut
end
end FactorGadget
