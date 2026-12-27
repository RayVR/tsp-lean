import FactorSwaps.LightPrices

/-!
# The mean price for a complementary pair of factors

Count all six rows for each coloring. Then add the bounds over
all colorings and divide by three times the number of colorings.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

open scoped Classical

def factorCharge (g : E → V × V) (A : Finset V) : ℕ :=
  if 4 ≤ A.card then 36 * (border g A).card else A.card * allowance A.card

theorem row_balance (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hG : Girth g 6) (hp : Proper g k) (D : Finset E) :
    120 * (∑ i : Duo, (clusters g (factor k i ∪ D) univ).parts.card) +
      12 * (∑ v ∈ (large g D)ᶜ, extra (portsTo g (large g D) v).card) ≤
      120 * (∑ i : Duo, (hits g D (factor k i)).card) +
        ∑ v ∈ (large g D)ᶜ, lightFee g D k v := by
  have ht := sum_le_sum (s := univ) fun (i : Duo) _ =>
    small_total hG (factor_two hl hp i) (factor_even hp i) D
  have hs : (∑ i : Duo, ∑ v, smallFee g D (factor k i) v) =
      ∑ v ∈ (large g D)ᶜ, ∑ i : Duo, smallFee g D (factor k i) v := by
    rw [sum_comm]
    refine (sum_subset (subset_univ _) ?_).symm
    intro v _ hv
    exact sum_eq_zero fun i _ => fee_zero (not_not.mp (mt mem_compl.mpr hv)) _
  rw [← mul_sum,sum_add_distrib,← mul_sum,hs] at ht
  simp only [lightFee,sum_add_distrib,← mul_sum]
  omega

private theorem count_rows (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : PackedCuts g) (hG : Girth g 6) (hp : Proper g k) (D : Finset E) :
    120 * (∑ i : Duo, (clusters g (factor k i ∪ D) univ).parts.card) ≤
      720 + 36 * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card)
        + ∑ v ∈ (large g D)ᶜ, lightFee g D k v := by
  have := hits_bound hg hl hw hp D
  have := row_balance hl hG hp D
  omega

theorem charge_sum (g : E → V × V) (D : Finset E) :
    (∑ A ∈ (clusters g D univ).parts, factorCharge g A) =
      36 * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card)
        + ∑ v ∈ (large g D)ᶜ, allowance (cell g D v).card := by
  let f (v : V) := if v ∈ (large g D)ᶜ then allowance (cell g D v).card else 0
  have hsum : ∑ v ∈ (large g D)ᶜ, allowance (cell g D v).card =
      ∑ A ∈ (clusters g D univ).parts, ∑ v ∈ A, f v := by
    rw [sum_parts]
    simp only [f,sum_ite_mem,univ_inter]
  rw [hsum,mul_sum,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  have hf (v) (hv : v ∈ A) : f v = if 4 ≤ A.card then 0 else allowance A.card := by
    simp [f,part_large ha hv,cell,(clusters g D univ).part_eq_of_mem ha hv,ite_not]
  rw [sum_congr rfl hf,sum_const,smul_eq_mul]
  unfold factorCharge
  split <;> simp

theorem count_colorings (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : PackedCuts g) (hG : Girth g 6) (D : Finset E) :
    720 * (∑ k : Coloring g, (clusters g (firstPair k.val ∪ D) univ).parts.card) ≤
      Fintype.card (Coloring g) * (720 + ∑ A ∈ (clusters g D univ).parts, factorCharge g A) := by
  let f (X : Finset E) := (clusters g (X ∪ D) univ).parts.card
  have hsum : (∑ k : Coloring g, ∑ i : Duo, f (factor k.val i)) =
      6 * ∑ k : Coloring g, f (firstPair k.val) := by
    rw [sum_comm]
    simp_rw [color_sum g f]
    rw [sum_const,smul_eq_mul,card_univ,duo_card]
  have h := sum_le_sum (s := univ) fun (k : Coloring g) _ =>
    count_rows hg hl hw hG k.property D
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_univ] at h
  have hlight := sum_le_sum (s := (large g D)ᶜ) fun v hv =>
    light_sum hg hl hG (mem_compl.mp hv)
  rw [sum_comm,← mul_sum] at hlight
  unfold f at hsum
  rw [hsum] at h
  rw [charge_sum,← add_assoc,mul_add]
  exact le_trans (by rw [← mul_assoc] at h; exact h) (add_le_add le_rfl hlight)

theorem factor_price [Nonempty (Coloring g)] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : PackedCuts g) (hG : Girth g 6) (D : Finset E) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤
      ∑ A ∈ (clusters g D univ).parts, (factorCharge g A : ℝ) / 360 := by
  have hc : 0 < (Fintype.card (Coloring g) : ℝ) := by exact_mod_cast Fintype.card_pos
  let f (X : Finset E) := ((clusters g (X ∪ D) univ).parts.card : ℝ)
  have ht : 720 * (∑ k : Coloring g, f (firstPair k.val)) ≤
      (Fintype.card (Coloring g) : ℝ) *
        (720 + ∑ A ∈ (clusters g D univ).parts, (factorCharge g A : ℝ)) := by
    unfold f
    exact_mod_cast count_colorings hg hl hw hG D
  rw [← mul_sum,inv_mul_le_iff₀ hc,← sum_div]
  change (∑ k : Coloring g, (f (firstPair k.val) - 1 + (f (univ \ firstPair k.val) - 1))) ≤ _
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    other_color_sum g f]
  linarith only [ht]

#print axioms count_colorings
#print axioms factor_price

end
end RailBridge.FactorSwap
