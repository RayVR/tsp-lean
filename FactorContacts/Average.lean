import FactorContacts.Rows

/-!
# From six component counts to the mean repair cost

The three complementary pairs have the same mean as a uniform pair
and its complement. Subtract one component from each of the six rows.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}
    {R : Finset V} {q : ℝ}

def opposite (i : Duo) : Duo :=
  ⟨i.valᶜ,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_compl,Fintype.card_fin,duo_size]⟩⟩

theorem opposite_factor (k : E → Fin 4) (i : Duo) :
    factor k (opposite i) = univ \ factor k i := by
  ext
  simp [opposite]

theorem mean_pair (g : E → V × V) (D : Finset E) (k : E → Fin 4) :
    ∑ i : Duo, (1/6) * pairExcess g D (factor k i) = (rowCount g D k : ℝ) / 3 - 2 := by
  let x i := ((clusters g (factor k i ∪ D) univ).parts.card : ℝ) - 1
  have ho : Function.Involutive opposite := fun i => Subtype.ext (compl_compl i.val)
  have h : ∑ i, x (opposite i) = ∑ i, x i := Equiv.sum_comp ho.toPerm x
  have hx : ∑ i, x i = (rowCount g D k : ℝ) - 6 := by
    unfold x rowCount
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,duo_card]
    push_cast
    ring
  have hy (i) : pairExcess g D (factor k i) = x i + x (opposite i) := by
    unfold x
    rw [opposite_factor]
    rfl
  simp_rw [hy]
  rw [← mul_sum,sum_add_distrib,h,hx]
  ring

/-- A common bound on the six row counts gives a mean price for the pair. -/
theorem price_from_rows [Nonempty (Coloring g)] (ht :
    ∑ k : Coloring g, (rowCount g D k.val : ℝ) ≤ Fintype.card (Coloring g) * (6 + 3 * q)) :
    ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤ q := by
  let f (X : Finset E) := ((clusters g (X ∪ D) univ).parts.card : ℝ)
  have hsum : (∑ k : Coloring g, ∑ i : Duo, f (factor k.val i)) =
      6 * ∑ k : Coloring g, f (firstPair k.val) := by
    rw [sum_comm]
    simp_rw [color_sum g f]
    rw [sum_const,nsmul_eq_mul,card_univ,duo_card]
    norm_num
  unfold rowCount at ht
  push_cast at ht
  change (∑ k : Coloring g, ∑ i : Duo, f (factor k.val i)) ≤ _ at ht
  have hc : 0 < (Fintype.card (Coloring g) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hsum] at ht
  rw [← mul_sum,inv_mul_le_iff₀ hc]
  change (∑ k : Coloring g, (f (firstPair k.val) - 1 + (f (univ \ firstPair k.val) - 1))) ≤ _
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    other_color_sum g f]
  linarith only [ht]

def partRate (q : ℝ) (A : Finset V) : ℝ := if 4 ≤ A.card then 1 else q * A.card

theorem rate_sum (g : E → V × V) (D : Finset E) (q : ℝ) :
    (∑ A ∈ (clusters g D univ).parts, partRate q A) =
      (largeCount g D : ℝ) + q * ((large g D)ᶜ.card : ℝ) := by
  have hm : (large g D)ᶜ.card =
      ∑ A ∈ (clusters g D univ).parts, if 4 ≤ A.card then 0 else A.card := by
    let w (v : V) := if v ∈ (large g D)ᶜ then 1 else 0
    have hw : (large g D)ᶜ.card = ∑ A ∈ (clusters g D univ).parts, ∑ v ∈ A, w v := by
      rw [sum_parts]
      simp only [w,← card_filter,filter_mem_eq_inter,univ_inter]
    rw [hw]
    refine sum_congr rfl fun A ha => ?_
    have he (v) (hv : v ∈ A) : w v = if 4 ≤ A.card then 0 else 1 := by
      simp [w,part_large ha hv,ite_not]
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
    split <;> simp
  rw [largeCount,card_filter,hm]
  push_cast
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  unfold partRate
  split <;> simp

theorem rate_erase (hq : q ≤ 1/3) (hr : R ∈ (clusters g D univ).parts) :
    (largeCount g D : ℝ) - 1 + q * ((large g D)ᶜ.card : ℝ) ≤
      ∑ A ∈ (clusters g D univ).parts.erase R, partRate q A := by
  have hh := rate_sum g D q
  rw [← add_sum_erase _ _ hr] at hh
  have hb : partRate q R ≤ 1 := by
    unfold partRate
    split
    · exact le_rfl
    next h =>
      have h3 : (R.card : ℝ) ≤ 3 := by exact_mod_cast (show R.card ≤ 3 by omega)
      linarith only [h3,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) R.card)]
  linarith only [hh,hb]

theorem factor_rate (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h10 : LongFactors g k) (hr : R ∈ (clusters g D univ).parts) :
    ∑ i, (1/6) * pairExcess g D (factor k i) ≤
      ∑ A ∈ (clusters g D univ).parts.erase R, partRate (9/40) A := by
  rw [mean_pair]
  have hh : (80:ℝ) * rowCount g D k ≤ 240 * largeCount g D + 240 + 54 * (large g D)ᶜ.card := by
    exact_mod_cast ten_rows hg hp hl h8 h10 D
  exact (le_trans (by linarith only [hh]) (rate_erase (by norm_num) hr))

#print axioms factor_rate

end
end RailBridge.FactorSwap
