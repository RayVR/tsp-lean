import TurnJoins.Discount

/-!
# Six factors of a specified proper coloring

A fixed coloring suffices if its two-color cycles have length eight
or more. This permits a choice of different colors on two specified edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

private theorem fixed_charge (hg : Quartic g) (hk : Proper g k) (hv : v ∉ large g D) :
    3 * (8 * extra (portsTo g (large g D) v).card + (missed g D k (large g D) v).card * 10) ≤
      2 * allowance (cell g D v).card := by
  have hn := ports_le hg (large g D) v
  have hm := missed_le (D := D) hk hv
  have ht := port_limit (v := v) (D := D) hg
  generalize (portsTo g (large g D) v).card = p at *
  have he : ∀ i : ℕ, i ≤ 4 → (4-i).choose 2 =
      (if i = 0 then 6 else if i = 1 then 3 else if i = 2 then 1 else 0) := by
    intro i hi
    interval_cases i <;> decide
  rw [he _ hn] at hm
  unfold allowance extra
  split_ifs at * <;> omega

/-- The estimate uses the lengths in one coloring. Other colorings
of the same graph can have shorter cycles. -/
theorem fixed_rows (hg : Quartic g) (hk : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g)
    (hc : ∀ (i : Duo) (A : Finset V), A.Nonempty → Closed g (factor k i) A → 8 ≤ A.card)
    (D : Finset E) :
    120 * rowCount g D k ≤ 360 + ∑ A ∈ (clusters g D univ).parts, tenUnits A := by
  have ht := weighted_rows g D k (fun _ _ => 10) (by
    intro i A ha he
    rw [sum_const,smul_eq_mul]
    have := hc i A ha he
    omega)
  simp only [sum_const,smul_eq_mul] at ht
  have hv := sum_le_sum (s := (large g D)ᶜ) fun v hv =>
    fixed_charge (D := D) hg hk (mem_compl.mp hv)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hv
  have hs := ten_labels hg hk hl hw D
  simp only [metCount,label_hits] at ht
  dsimp only at hs
  rw [ten_units_sum]
  omega

theorem fixed_price (hg : Quartic g) (hk : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : Ten.CutBound g)
    (hc : ∀ (i : Duo) (A : Finset V), A.Nonempty → Closed g (factor k i) A → 8 ≤ A.card)
    (D : Finset E) :
    ∑ i : Duo, (1/6) * pairExcess g D (factor k i) ≤
      (∑ A ∈ (clusters g D univ).parts, (tenUnits A : ℝ)/360) - 1 := by
  have ht : (120:ℝ) * rowCount g D k ≤
      360 + ∑ A ∈ (clusters g D univ).parts, (tenUnits A : ℝ) := by
    exact_mod_cast fixed_rows hg hk hl hw hc D
  rw [mean_pair,← sum_div]
  linarith only [ht]

#print axioms fixed_price


end
end RailBridge.FactorSwap
