import CablePrices
import BlockCycles

/-!
# Connector prices for the cubic networks

Price each core edge by the sum on its four arms.
For each connector the two colors use one arm on each side in total.
The same arm index suffices for the full connector set.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {d : B × Fin 3 ≃ E × Bool}

/-- The arm costs include all four edges incident to the shared vertex. -/
def fee (d : B × Fin 3 ≃ E × Bool) (w : B × Link → ℝ) (e : E) : ℝ :=
  ∑ u : Bool, ∑ v : Bool, w (lead d (fun j b => .inl (j,b)) e (u,v))

def onArm (a : B × Link) : Bool := a.2.isLeft

omit [DecidableEq B] [DecidableEq E] in
theorem fee_total (d : B × Fin 3 ≃ E × Bool) (w : B × Link → ℝ) :
    ∑ e, fee d w e = ∑ a, if onArm a then w a else 0 := by
  let f := fun t : B × Fin 3 => ∑ v : Bool, w (t.1,.inl (t.2,v))
  have h := Equiv.sum_comp d.symm f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type (f := fun a : B × Link => if onArm a then w a else 0)]
  simpa [f,onArm,fee,lead,Link,Fintype.sum_sum_type,Fintype.sum_prod_type] using h

omit [Fintype B] [Fintype E] [DecidableEq E] in
theorem arm_selection (d : B × Fin 3 ≃ E × Bool) (R : Finset E)
    (w : B × Link → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ v, 2 * (∑ a ∈ extra d R false v ∪ extra d R true v, w a) ≤ ∑ e ∈ R, fee d w e := by
  let t (u v : Bool) := ∑ e ∈ R, w (lead d (fun j b => .inl (j,b)) e (u,v))
  let y (v : Bool) := ∑ a ∈ extra d R false v ∪ extra d R true v, w a
  have h (v : Bool) : y v ≤ t true v + t false v := by
    have hi : 0 ≤ ∑ a ∈ extra d R false v ∩ extra d R true v, w a :=
      sum_nonneg fun a _ => hw a
    refine (le_add_of_nonneg_right hi).trans ?_
    dsimp only [y]
    rw [sum_union_inter]
    exact add_le_add (sum_image_le_of_nonneg fun a _ => hw a)
      (sum_image_le_of_nonneg fun a _ => hw a)
  have hsum : (∑ e ∈ R, fee d w e) =
      t true true + t true false + (t false true + t false false) := by
    simp only [fee,Fintype.sum_bool,sum_add_distrib,t]
    ac_rfl
  change ∃ v, 2 * y v ≤ _
  by_cases hv : y true ≤ y false
  · exact ⟨true,by linarith [h true,h false]⟩
  exact ⟨false,by linarith [h true,h false]⟩

variable {β : ℝ}

def allowance (β : ℝ) (a : B × Link) : ℝ := if onArm a then β/2 else 0

/-- A price test on the core suffices. The connector charge on internal edges is zero. -/
theorem lift_prices (hd : Distinct d) (h : CorePrices d β)
    (w : B × Link → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ s H : Finset (B × Link), EvenState (network d piece) s ∧
      Connected (network d piece) (s ∪ H) ∧ Connected (network d piece) (sᶜ ∪ H) ∧
      (∑ e ∈ H, w e) ≤ ∑ e, allowance β e * w e := by
  obtain ⟨A,R,he,hc,hprice⟩ := h (fee d w)
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _)
  obtain ⟨v,hv⟩ := arm_selection d R w hw
  have hf : (color (stripes d A) false)ᶜ = color (stripes d A) true := by
    ext e
    simp [color]
  refine ⟨color (stripes d A) false,extra d R false v ∪ extra d R true v,
    even_of_degree_two (stripes_degree hd he false),?_,?_,?_⟩
  · exact connected_mono (stripe_connect hd he hc false v) (union_subset_union_right subset_union_left)
  · rw [hf]
    exact connected_mono (stripe_connect hd he hc true v) (union_subset_union_right subset_union_right)
  have hsum : (∑ e, allowance β e * w e) = (β/2) * ∑ e, fee d w e := by
    rw [fee_total,mul_sum]
    apply sum_congr rfl
    intro a _
    simp [allowance,ite_mul,mul_ite]
  rw [hsum]
  linarith

#print axioms fee_total
#print axioms arm_selection
#print axioms lift_prices

end
end Petersen.Blocks
