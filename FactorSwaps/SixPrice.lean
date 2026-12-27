import FactorSwaps.SixLevels
import FactorSwaps.Tours

/-!
# A common allowance at every price level

The largest part needs only the charge from the six factors.
Its saving gives a term inversely proportional to the number of vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

open scoped Classical
open CycleMixture

variable {R : Finset V}

private theorem save_root (hw : Ten.CutBound g) (h6 : 6 ≤ Fintype.card V)
    (hr : R ∈ (clusters g D univ).parts)
    (hmax : ∀ A ∈ (clusters g D univ).parts, A.card ≤ R.card) :
    2 * (13/70) * (∑ A ∈ (clusters g D univ).parts.erase R, levelFee A) +
      (1-13/70) * (∑ A ∈ (clusters g D univ).parts, (factorCharge g A : ℝ) / 360) +
      13/11200 * (border g R).card ≤
      37/448 * ∑ A ∈ (clusters g D univ).parts, ((border g A).card : ℝ) := by
  let P := clusters g D univ
  have h (A) (ha : A ∈ P.parts.erase R) : A.card ≤ (univ \ A).card := by
    obtain ⟨hne,hA⟩ := mem_erase.mp ha
    exact (hmax A hA).trans (card_le_card fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hr hA hne.symm) hv⟩)
  have hs := sum_le_sum (s := P.parts.erase R) fun A ha =>
    part_price (g := g) hw (P.nonempty_of_mem_parts (mem_erase.mp ha).2) (h A ha)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
  have ht := root_price hw h6 (P.nonempty_of_mem_parts hr)
  rw [← add_sum_erase _ (fun A => (factorCharge g A : ℝ)/360) hr,
    ← add_sum_erase _ (fun A => ((border g A).card : ℝ)) hr]
  unfold P at hs
  linarith only [hs,ht]

private theorem root_share (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : Ten.CutBound g)
    (hr : R ∈ (clusters g D univ).parts) :
    (∑ A ∈ (clusters g D univ).parts, (border g A).card) ≤ Fintype.card V * (border g R).card := by
  let P := clusters g D univ
  by_cases h : R = univ
  · subst R
    rw [univ_border,card_empty,mul_zero]
    refine le_of_eq (sum_eq_zero fun A hA => ?_)
    obtain ⟨v,hv⟩ := P.nonempty_of_mem_parts hA
    have hEq : A = univ := P.eq_of_mem_parts hA hr hv (mem_univ v)
    rw [hEq,univ_border,card_empty]
  have h₁ := card_pos.mpr (P.nonempty_of_mem_parts hr)
  have h₂ : 1 ≤ (univ \ R).card := by
    rw [card_sdiff (subset_univ R)]
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ R,h⟩)
    omega
  have h₄ := shore_bound hw (s := 1) le_rfl h₁ h₂
  have hA (A : Finset V) : (border g A).card ≤ A.card * 4 := by
    have := paid_counts hg hl A
    omega
  have hsum := sum_le_sum (s := P.parts) fun A _ => hA A
  rw [← sum_mul,P.sum_card_parts,card_univ] at hsum
  exact hsum.trans (Nat.mul_le_mul_left _ h₄)

private theorem spread {t n p r : ℝ} (hn : 6 ≤ n) (ht : t ≤ n*r)
    (hs : t ≤ 2*p) :
    37/448*t - 13/11200*r ≤ (37/224 - 13/(5600*n))*p := by
  have hn' : 0 < n := by linarith
  have h : 0 ≤ 37/448 - 13/(11200*n) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hdiv : 13 / (11200*n) * t ≤ 13/11200 * r := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [ht]
  refine le_trans (b := (37/448 - 13/(11200*n)) * t) (by linarith) ?_
  refine (mul_le_mul_of_nonneg_left hs h).trans_eq ?_
  field_simp
  ring

theorem six_price [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g)
    (hG : Girth g 6) (hw : Ten.CutBound g) (D : Finset E) :
    2 * (13/70) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-13/70) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤
      (37/224 - 13/(5600 * Fintype.card V)) * (univ \ D).card := by
  let P := clusters g D univ
  have hl := hG.loopless (by decide)
  obtain ⟨R,hr,hmax⟩ := exists_max_image P.parts Finset.card
    ⟨P.part (Classical.arbitrary V),P.part_mem.mpr (mem_univ _)⟩
  have h6 : 6 ≤ Fintype.card V := by
    let k := Classical.arbitrary (Coloring g)
    rw [← card_univ]
    exact hG.lower (first_two hl k.property) univ_nonempty (fun _ _ => by simp)
  have hu := level_price (quartic_joins hg) (CycleMidpoint.quartic_even hg) hw hr hmax
  have hm := factor_price hg hl hw hG D
  have hsave := save_root hw h6 hr hmax
  have hs : ∑ A ∈ P.parts, (border g A).card ≤ 2 * (univ \ D).card := by
    simpa [P,show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
  have hb := spread (n := (Fintype.card V : ℝ)) (p := ((univ \ D).card : ℝ))
    (t := ∑ A ∈ P.parts, ((border g A).card : ℝ)) (r := ((border g R).card : ℝ))
    (by exact_mod_cast h6) (by exact_mod_cast root_share hg hl hw hr)
    (by exact_mod_cast hs)
  unfold P at hb
  linarith only [hu,hm,hsave,hb]

#print axioms six_price

end
end RailBridge.FactorSwap
