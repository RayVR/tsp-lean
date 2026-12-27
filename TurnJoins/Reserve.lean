import TurnJoins.Small

/-!
# Four spare edges from the fifth paid edge

The same distribution gives the strict edge bound and four spare
edges on each set of five or more paid edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [DecidableEq E] in
private theorem turn_units (hw : Ten.CutBound g) (ha : A.Nonempty)
    (hs : A.card ≤ (univ \ A).card) :
    2/5 * levelFee 4 A + 1/10 * (if 4 ≤ A.card then (7:ℝ)/6 else A.card/3) +
      7/10 * (tenUnits A / (360:ℝ)) ≤ 199/2400 * (border g A).card := by
  have hh : tenUnits A ≤ factorCharge g A := by
    unfold tenUnits factorCharge
    split
    next h =>
      have ht : 10 ≤ (border g A).card := shore_bound hw (by decide : 1 ≤ 4) h (h.trans hs)
      omega
    exact le_rfl
  have ht : (tenUnits A : ℝ) ≤ factorCharge g A := by exact_mod_cast hh
  linarith only [ht,turn_charge hw ha hs]

omit [DecidableEq E] in
private theorem root_units (hw : Ten.CutBound g) (ha : R.Nonempty) (hs : 3 ≤ (univ \ R).card) :
    7/10 * (tenUnits R / (360:ℝ) - 1) + 199/1200 * 4 ≤ 199/2400 * (border g R).card := by
  have hn := card_pos.mpr ha
  by_cases h : 4 ≤ R.card
  · have hc : (8:ℝ) ≤ (border g R).card := by
      exact_mod_cast shore_bound hw (by decide : 1 ≤ 3) (by omega) hs
    norm_num [tenUnits,h]
    linarith
  have hc := shore_bound hw hn le_rfl (by omega : R.card ≤ (univ \ R).card)
  have he : 2 * ((R.card : ℝ) + 1) ≤ (border g R).card := by
    rw [min_eq_left (by omega)] at hc
    exact_mod_cast hc
  interval_cases hA : R.card <;>
    norm_num [tenUnits,allowance,hA] <;> push_cast at he <;> linarith only [he]

/-- The price test with the cost of four edges in reserve.
Four paid edges can isolate one vertex, so start at five. -/
theorem turn_reserve [Nonempty V] [Nonempty (Coloring g)]
    (hg : Quartic g) (hw : Ten.CutBound g) (hG : Girth g 6) (hX : Two g X)
    (hp : 5 ≤ (univ \ D).card) :
    2/5 * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      1/10 * pairExcess g D X + 7/10 * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ 199/1200 * (((univ \ D).card : ℝ) - 4) := by
  let P := clusters g D univ
  have hl := hG.loopless (by decide)
  obtain ⟨R,hr,hmax⟩ := exists_max_image P.parts Finset.card
    ⟨P.part (Classical.arbitrary V),P.part_mem.mpr (mem_univ _)⟩
  have hu := level_price (m := 4) (quartic_joins hg) (CycleMidpoint.quartic_even hg)
    (fun {_ _} => shore_bound hw) hr hmax
  by_cases hsmall : (univ \ R).card < 3
  · have hc (k : Coloring g) : pairExcess g D (firstPair k.val) = 0 :=
      covers_pair hg hG (first_two hl k.property) hr (by omega)
    simp only [hc,covers_pair hg hG hX hr (by omega),mul_zero,sum_const_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2/5)).trans
      (four_discount hw hr hmax hp)
  have ht := forced_price hg hw hG hX hr
  have hm := ten_units_price hg hl hw hG D
  have h (A) (ha : A ∈ P.parts.erase R) : A.card ≤ (univ \ A).card := by
    obtain ⟨hne,hA⟩ := mem_erase.mp ha
    exact (hmax A hA).trans (card_le_card fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hr hA hne.symm) hv⟩)
  have hs := sum_le_sum (s := P.parts.erase R) fun A ha =>
    turn_units hw (P.nonempty_of_mem_parts (mem_erase.mp ha).2) (h A ha)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have hh := root_units hw (P.nonempty_of_mem_parts hr) (by omega)
  have hb : (∑ A ∈ P.parts, ((border g A).card : ℝ)) ≤ 2 * (univ \ D).card := by
    have hb := border_sum_le (g := g) (univ \ D)
    rw [show univ \ (univ \ D) = D by ext; simp] at hb
    exact_mod_cast hb
  rw [← add_sum_erase _ (fun A => (tenUnits A : ℝ)/360) hr] at hm
  rw [← add_sum_erase _ (fun A => ((border g A).card : ℝ)) hr] at hb
  unfold P at hs
  linarith only [hu,ht,hm,hs,hh,hb]

#print axioms turn_reserve

end
end RailBridge.FactorSwap
