import ShoreSums.NineCost
import FactorContacts.Average

/-!
# Mean price at nine exits

The mean excess costs one ninth of each large boundary.
Small parts pay for components that miss the large parts and
for the vertices in the complement in the boundary sum.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

private theorem nine_rows (hw : ShoreSum g 108 12) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 8) (D : Finset E) :
    1440 * (∑ k : Coloring g, rowCount g D k.val) ≤
      Fintype.card (Coloring g) * (8640 + 480 *
        (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card) +
        1070 * (large g D)ᶜ.card) := by
  let L := large g D
  let C (k : Coloring g) v := 5 * nineCost (portsTo g L v).card (portsTo g (near g L 2) v).card +
    18 * missedFee g D k.val L v
  have h (k : Coloring g) :
      1440 * rowCount g D k.val ≤ 8640 + 480 *
        (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card) +
        80 * Lᶜ.card + ∑ v ∈ Lᶜ, C k v := by
    have hr := hw.nine_hits hg k.property hl D
    have hm := all_row_weights hG hl k.property D
    simp only [C,L,sum_add_distrib,← mul_sum]
    omega
  have hu := sum_le_sum (s := univ) fun k _ => h k
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_univ,sum_comm] at hu
  have hv : (∑ v ∈ Lᶜ, ∑ k : Coloring g, C k v) ≤
      ∑ _v ∈ Lᶜ, 990 * Fintype.card (Coloring g) :=
    sum_le_sum fun v hv => mean_nine_vertex hg hG hl (mem_compl.mp hv) D
  rw [sum_const,smul_eq_mul] at hv
  unfold L at hu hv
  exact hu.trans (by nlinarith only [hv])

theorem ShoreSum.nine_mean [Nonempty (Coloring g)] (hw : ShoreSum g 108 12) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 8) (D : Finset E) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤
      (∑ A ∈ (clusters g D univ).parts, if 4 ≤ A.card then ((border g A).card : ℝ) / 9 else 0) +
      (107/432) * (large g D)ᶜ.card := by
  apply price_from_rows
  have ht : (1440:ℝ) * (∑ k : Coloring g, (rowCount g D k.val : ℝ)) ≤
      Fintype.card (Coloring g) * (8640 + 480 *
        (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, ((border g A).card : ℝ)) +
        1070 * ((large g D)ᶜ.card : ℝ)) := by
    exact_mod_cast nine_rows hw hg hl hG D
  rw [← sum_filter,← sum_div]
  linarith only [ht]

#print axioms ShoreSum.nine_mean

end
end RailBridge.FactorSwap
