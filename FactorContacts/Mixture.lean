import FactorContacts.Average
import FactorSwaps.EightTours

/-!
# A mixture that pays no charge on the root

The uniform even law charges a part by its cut level.
The six factors charge one per large part and a fixed rate per outside vertex.
The discount of one unit removes the root from the second sum as well.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}
    {R : Finset V} {a b q : ℝ}

open CycleMixture

private theorem rate_part (hg : Quartic g) (hG : Girth g 4)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (ha : a ≤ 1/2) (hb : 0 ≤ b) (hq : q ≤ 1/4)
    (h1 : a/2 + (1-a)*q ≤ 4*b) (h4 : a/8 + (1-a) ≤ 8*b)
    (hn : A.Nonempty) (hs : A.card ≤ (univ \ A).card) :
    2*a*levelFee 3 A + (1-a)*partRate q A ≤ b * (border g A).card := by
  have hn' := card_pos.mpr hn
  have hc := eight_levels hg hG h8 hn' le_rfl hs
  have h : b * (2 * ((min A.card 3 : ℕ) + (1:ℝ))) ≤ b * (border g A).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hb
  refine le_trans ?_ h
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1-a by linarith)
  by_cases hx : 4 ≤ A.card
  · rw [partRate,if_pos hx,levelFee,min_eq_right (show 3 ≤ A.card by omega)]
    norm_num
    linarith only [h4]
  interval_cases he : A.card <;> norm_num [partRate,levelFee,he] <;>
    linarith only [h1,h4,hq',ha]

theorem mixture_rate [Nonempty V] (hg : Quartic g) (hG : Girth g 4)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (ha0 : 0 ≤ a) (ha : a ≤ 1/2) (hb : 0 ≤ b) (hq : q ≤ 1/4)
    (h1 : a/2 + (1-a)*q ≤ 4*b) (h4 : a/8 + (1-a) ≤ 8*b)
    {y : ℝ} (hy : ∀ R ∈ (clusters g D univ).parts,
      y ≤ ∑ A ∈ (clusters g D univ).parts.erase R, partRate q A) :
    2*a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * y ≤ 2*(b - b / Fintype.card V) * (univ \ D).card := by
  let P := clusters g D univ
  have hl := hG.loopless (by decide)
  obtain ⟨R,hr,hmax⟩ := exists_max_image P.parts Finset.card
    ⟨P.part (Classical.arbitrary V),P.part_mem.mpr (mem_univ _)⟩
  have hu := level_price (m := 3) (quartic_joins hg) (CycleMidpoint.quartic_even hg)
    (fun {_ _} => eight_levels hg hG h8) hr hmax
  have h (A) (ha : A ∈ P.parts.erase R) : A.card ≤ (univ \ A).card := by
    obtain ⟨hne,hA⟩ := mem_erase.mp ha
    exact (hmax A hA).trans (card_le_card fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.disjoint hr hA hne.symm) hv⟩)
  have hc := sum_le_sum (s := P.parts.erase R) fun A he =>
    rate_part hg hG h8 ha hb hq h1 h4 (P.nonempty_of_mem_parts (mem_erase.mp he).2) (h A he)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hc
  have hs : ∑ A ∈ P.parts, (border g A).card ≤ 2 * (univ \ D).card := by
    simpa [P,show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
  have ht := spread (b := b) (c := b) (n := (Fintype.card V : ℝ)) (p := ((univ \ D).card : ℝ))
    (t := ∑ A ∈ P.parts, ((border g A).card : ℝ)) (r := ((border g R).card : ℝ))
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast root_share hg hl hr)
    (by exact_mod_cast hs) hb le_rfl
  rw [← add_sum_erase _ _ hr] at ht
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*a))
    (mul_le_mul_of_nonneg_left (hy R hr) (show 0 ≤ 1-a by linarith))).trans (hc.trans ?_)
  linarith only [ht]

#print axioms mixture_rate

end
end RailBridge.FactorSwap
