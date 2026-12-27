import ShoreSums.TwoThresholds
import FactorContacts.Average

/-!
# Mean price at scale ten

The sum of the six charges at a singleton is at most 102 units.
This leaves room for the cost of the outside vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

private theorem total_rows (hw : ShoreSum g 1999 200) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 6) (D : Finset E) :
    239880 * (∑ k : Coloring g, rowCount g D k.val) ≤
      Fintype.card (Coloring g) * (1999 * 720 + 2000 * (∑ A ∈ (clusters g D univ).parts, factorCharge g A)
        + 720 * (large g D)ᶜ.card) := by
  have h := sum_le_sum (s := univ) fun (k : Coloring g) _ => hw.ten_rows hg k.property hl hG D
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ] at h
  have ht := sum_le_sum (s := (large g D)ᶜ) fun v hv => light_sum hg hl hG (mem_compl.mp hv)
  rw [sum_comm,← mul_sum] at ht
  rw [charge_sum]
  exact h.trans (by nlinarith only [ht])

theorem ShoreSum.ten_mean [Nonempty (Coloring g)] (hw : ShoreSum g 1999 200) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 6) (D : Finset E) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤
      (∑ A ∈ (clusters g D univ).parts, 2000 * (factorCharge g A : ℝ) / (1999*360)) +
      (2/1999) * (large g D)ᶜ.card := by
  apply price_from_rows
  have ht : (239880:ℝ) * (∑ k : Coloring g, (rowCount g D k.val : ℝ)) ≤
      Fintype.card (Coloring g) * (1999 * 720 + 2000 * (∑ A ∈ (clusters g D univ).parts, (factorCharge g A : ℝ))
        + 720 * ((large g D)ᶜ.card : ℝ)) := by
    exact_mod_cast total_rows hw hg hl hG D
  rw [← sum_div,← mul_sum]
  linarith only [ht]

#print axioms ShoreSum.ten_mean

end
end RailBridge.FactorSwap
