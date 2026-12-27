import TurnMix.Special

/-!
# Three distributions at one price level

Give a uniform even set weight one fifth. Give a fixed pair of
factors one tenth. Use a uniform proper coloring for the rest.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [DecidableEq E] in
private theorem turn_charge (hw : Ten.CutBound g) (ha : A.Nonempty)
    (hs : A.card ≤ (univ \ A).card) :
    2/5 * levelFee 4 A + 1/10 * (if 4 ≤ A.card then (7:ℝ)/6 else A.card/3) +
      7/10 * (factorCharge g A / (360:ℝ)) ≤ 199/2400 * (border g A).card := by
  have hn : 1 ≤ A.card := card_pos.mpr ha
  have hc := shore_bound hw hn le_rfl hs
  by_cases h4 : 4 ≤ A.card
  · have hh : (10:ℝ) ≤ (border g A).card := by
      rw [min_eq_right h4] at hc
      exact_mod_cast hc
    simp only [levelFee,factorCharge,min_eq_right h4,if_pos h4]
    push_cast
    norm_num
    linarith only [hh]
  have h : 2 * ((A.card : ℝ) + 1) ≤ (border g A).card := by
    rw [min_eq_left (by omega)] at hc
    exact_mod_cast hc
  interval_cases hA : A.card <;>
    norm_num [levelFee,factorCharge,allowance,hA] <;> push_cast at h <;> linarith only [h]

/-- One tenth of the samples can use an arbitrary fixed factor pair.
The three distributions have a common repair bound. -/
theorem turn_price [Nonempty V] [Nonempty (Coloring g)]
    (hg : Quartic g) (hw : Ten.CutBound g) (hG : Girth g 6) (hX : Two g X)
    (D : Finset E) :
    2/5 * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      1/10 * pairExcess g D X + 7/10 * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ 199/1200 * (univ \ D).card := by
  let P := clusters g D univ
  have hl := hG.loopless (by decide)
  obtain ⟨R,hr,hmax⟩ := exists_max_image P.parts Finset.card
    ⟨P.part (Classical.arbitrary V),P.part_mem.mpr (mem_univ _)⟩
  have hu := level_price (m := 4) (quartic_joins hg) (CycleMidpoint.quartic_even hg)
    (fun {_ _} => shore_bound hw) hr hmax
  have ht := forced_price hg hw hG hX hr
  have hm := factor_price hg hl (ten_packed hw) hG D
  have h (A) (ha : A ∈ P.parts.erase R) : A.card ≤ (univ \ A).card := by
    obtain ⟨hne,hA⟩ := mem_erase.mp ha
    exact (hmax A hA).trans (card_le_card fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hr hA hne.symm) hv⟩)
  have hs := sum_le_sum (s := P.parts.erase R) fun A ha =>
    turn_charge hw (P.nonempty_of_mem_parts (mem_erase.mp ha).2) (h A ha)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have hh : 7/10 * (factorCharge g R / (360:ℝ)) ≤ 199/2400 * (border g R).card := by
    linarith only [root_price hg hl hG (P.nonempty_of_mem_parts hr),
      Nat.cast_nonneg (α := ℝ) (border g R).card]
  have hb : (∑ A ∈ P.parts, ((border g A).card : ℝ)) ≤ 2 * (univ \ D).card := by
    have hb := border_sum_le (g := g) (univ \ D)
    rw [show univ \ (univ \ D) = D by ext; simp] at hb
    exact_mod_cast hb
  rw [← add_sum_erase _ (fun A => (factorCharge g A : ℝ)/360) hr] at hm
  rw [← add_sum_erase _ (fun A => ((border g A).card : ℝ)) hr] at hb
  unfold P at hs hb hm
  linarith only [hu,ht,hm,hs,hh,hb]

#print axioms turn_price

end
end RailBridge.FactorSwap
