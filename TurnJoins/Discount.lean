import TurnJoins.Labels

/-!
# The discount for one free part

Each large part costs one, independent of its boundary size.
The total bound subtracts one even if all parts are small.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

def tenUnits (A : Finset V) := if 4 ≤ A.card then 360 else A.card * allowance A.card

theorem ten_units_sum (g : E → V × V) (D : Finset E) :
    (∑ A ∈ (clusters g D univ).parts, tenUnits A) =
      360 * largeCount g D + ∑ v ∈ (large g D)ᶜ, allowance (cell g D v).card := by
  have h := charge_sum g D
  have he : (∑ A ∈ (clusters g D univ).parts, tenUnits A) +
      36 * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card) =
      360 * largeCount g D + ∑ A ∈ (clusters g D univ).parts, factorCharge g A := by
    rw [largeCount,card_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    unfold tenUnits factorCharge
    split <;> simp [*]
  omega

theorem ten_units_rows (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g) (hG : Girth g 6) (D : Finset E) :
    120 * (∑ k : Coloring g, rowCount g D k.val) ≤
      Fintype.card (Coloring g) * (360 + ∑ A ∈ (clusters g D univ).parts, tenUnits A) := by
  have h := sum_le_sum (s := univ) fun (k : Coloring g) _ => ten_labels_rows hg k.property hl hw hG D
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ] at h
  have ht := sum_le_sum (s := (large g D)ᶜ) fun v hv => light_sum hg hl hG (mem_compl.mp hv)
  rw [sum_comm,← mul_sum] at ht
  rw [ten_units_sum]
  exact h.trans (by nlinarith only [ht])

theorem ten_units_price [Nonempty (Coloring g)] (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : Ten.CutBound g) (hG : Girth g 6) (D : Finset E) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤
      (∑ A ∈ (clusters g D univ).parts, (tenUnits A : ℝ)/360) - 1 := by
  apply price_from_rows
  have ht : (120:ℝ) * (∑ k : Coloring g, (rowCount g D k.val : ℝ)) ≤
      Fintype.card (Coloring g) * (360 + ∑ A ∈ (clusters g D univ).parts, (tenUnits A : ℝ)) := by
    exact_mod_cast ten_units_rows hg hl hw hG D
  rw [← sum_div]
  linarith only [ht]

#print axioms ten_units_price

end
end RailBridge.FactorSwap
