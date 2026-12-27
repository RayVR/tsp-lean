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

variable {a b c : ℝ} {m : ℕ}

private theorem save_root (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hG : Girth g 6)
    (ha : a ≤ 1) (hc : (1-a)/10 + c = b)
    (hp : ∀ A : Finset V, A.Nonempty → A.card ≤ (univ \ A).card →
      2*a*levelFee m A + (1-a)*(factorCharge g A / (360:ℝ)) ≤ b * (border g A).card)
    (hr : R ∈ (clusters g D univ).parts)
    (hmax : ∀ A ∈ (clusters g D univ).parts, A.card ≤ R.card) :
    2*a * (∑ A ∈ (clusters g D univ).parts.erase R, levelFee m A) +
      (1-a) * (∑ A ∈ (clusters g D univ).parts, (factorCharge g A : ℝ) / 360) +
      c * (border g R).card ≤
      b * ∑ A ∈ (clusters g D univ).parts, ((border g A).card : ℝ) := by
  let P := clusters g D univ
  have h (A) (ha : A ∈ P.parts.erase R) : A.card ≤ (univ \ A).card := by
    obtain ⟨hne,hA⟩ := mem_erase.mp ha
    exact (hmax A hA).trans (card_le_card fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hr hA hne.symm) hv⟩)
  have hs := sum_le_sum (s := P.parts.erase R) fun A ha =>
    hp A (P.nonempty_of_mem_parts (mem_erase.mp ha).2) (h A ha)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
  have ht := mul_le_mul_of_nonneg_left (root_price hg hl hG (P.nonempty_of_mem_parts hr))
    (sub_nonneg.mpr ha)
  rw [← add_sum_erase _ (fun A => (factorCharge g A : ℝ)/360) hr,
    ← add_sum_erase _ (fun A => ((border g A).card : ℝ)) hr]
  unfold P at hs
  linarith only [hs,ht,congrArg (fun x : ℝ => x * (border g R).card) hc]

private theorem root_share (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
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
  have h₄ : 4 ≤ (border g R).card := by
    obtain ⟨v,hv⟩ := card_pos.mp h₁
    obtain ⟨u,hu⟩ := card_pos.mp h₂
    rw [card_border_boundary]
    exact hg.cuts _ ⟨v,u,by simp [hv,(mem_sdiff.mp hu).2]⟩
  have hA (A : Finset V) : (border g A).card ≤ A.card * 4 := by
    have := paid_counts hg hl A
    omega
  have hsum := sum_le_sum (s := P.parts) fun A _ => hA A
  rw [← sum_mul,P.sum_card_parts,card_univ] at hsum
  exact hsum.trans (Nat.mul_le_mul_left _ h₄)

private theorem spread {t n p r : ℝ} (hn : 1 ≤ n) (ht : t ≤ n*r)
    (hs : t ≤ 2*p) (h0 : 0 ≤ c) (hc : c ≤ b) :
    b*t - c*r ≤ 2*(b - c/n)*p := by
  have hn' : 0 < n := by linarith
  have h : 0 ≤ b - c/n :=
    sub_nonneg.mpr ((div_le_iff₀ hn').mpr (hc.trans (le_mul_of_one_le_right (h0.trans hc) hn)))
  have hdiv : c/n * t ≤ c * r := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_left ht h0]
  refine le_trans (b := (b - c/n) * t) (by linarith) ?_
  exact (mul_le_mul_of_nonneg_left hs h).trans_eq (by ring)

theorem packed_price [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g)
    (hG : Girth g 6) (hw : PackedCuts g)
    (hcut : ∀ {A : Finset V} {s : ℕ}, 1 ≤ s → s ≤ A.card → s ≤ (univ \ A).card →
      2 * (min s m + 1) ≤ (border g A).card)
    (ha0 : 0 ≤ a) (ha : a ≤ 1) (h0 : 0 ≤ c) (hc : (1-a)/10 + c = b)
    (hp : ∀ A : Finset V, A.Nonempty → A.card ≤ (univ \ A).card →
      2*a*levelFee m A + (1-a)*(factorCharge g A / (360:ℝ)) ≤ b * (border g A).card)
    (D : Finset E) :
    2*a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤
      2*(b - c / Fintype.card V) * (univ \ D).card := by
  let P := clusters g D univ
  have hl := hG.loopless (by decide)
  obtain ⟨R,hr,hmax⟩ := exists_max_image P.parts Finset.card
    ⟨P.part (Classical.arbitrary V),P.part_mem.mpr (mem_univ _)⟩
  have hu := level_price (m := m) (quartic_joins hg) (CycleMidpoint.quartic_even hg) hcut hr hmax
  have hm := factor_price hg hl hw hG D
  have hsave := save_root hg hl hG ha hc hp hr hmax
  have hs : ∑ A ∈ P.parts, (border g A).card ≤ 2 * (univ \ D).card := by
    simpa [P,show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
  have hb := spread (n := (Fintype.card V : ℝ)) (p := ((univ \ D).card : ℝ))
    (t := ∑ A ∈ P.parts, ((border g A).card : ℝ)) (r := ((border g R).card : ℝ))
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast root_share hg hl hr)
    (by exact_mod_cast hs) h0 (show c ≤ b by linarith)
  unfold P at hb
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*a))
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha))).trans ((le_sub_iff_add_le.mpr hsave).trans hb)

theorem six_price [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g)
    (hG : Girth g 6) (hw : Ten.CutBound g) (D : Finset E) :
    2 * (13/70) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-13/70) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤
      (37/224 - 13/(5600 * Fintype.card V)) * (univ \ D).card := by
  have h := packed_price (a := 13/70) (b := 37/448) (c := 13/11200) (m := 4)
    hg hG (ten_packed hw) (fun {_ _} => shore_bound hw)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => part_price hw) D
  refine h.trans_eq ?_
  ring

#print axioms six_price

end
end RailBridge.FactorSwap
