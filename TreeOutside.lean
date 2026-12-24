import TreeComparison

/-!
# The price off a minimum tree and one more edge

At a nonempty price level each free part has a boundary of at
least three interior edges. A minimum tree and a specified edge
use at most two thirds of the edges above each threshold.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → Option V × Option V} {w : E → ℝ}
    {c : (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

private theorem extra_rank (h : BalancedTest g none r s w c ρ p x H)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (o : V) {t : ℝ} (ht : 0 ≤ t) {P : Finset E}
    (hp : ∀ d, d ∈ P ↔ t < w d) (hne : P.Nonempty) :
    3 * (repairRank (interior g o) ∅ P + 1) ≤ 2 * P.card := by
  letI : Nonempty V := ⟨o⟩
  let G := interior g o
  let Q := clusters G (univ \ P) univ
  have hall : Connected G univ := interior_connected hg o
  have hnz : repairRank G ∅ P ≠ 0 := by
    intro hz
    have hc := (repairRank_eq_zero_iff hall _ _).mp hz
    rw [empty_union] at hc
    obtain ⟨e,he⟩ := hne
    have hs : SparseLevels G w := h.sparse (fun _ => ⟨away_of_interior,fun h' => h'.interior o⟩)
    obtain ⟨f,hf,hh⟩ := hs.cut (ht.trans_lt ((hp _).mp he))
    exact hf (hc f (fun d hd => hh d ((not_lt.mp (mt (hp d).mpr (mem_compl.mp hd))).trans_lt
      ((hp e).mp he))) _ _)
  have hq : Q.parts.card = repairRank G ∅ P + 1 := by
    simpa [Q,compl_eq_univ_sdiff] using parts_repair hall ∅ P
  have hb (B) (hb : B ∈ Q.parts) : 3 ≤ (border G B).card := by
    have hpos : 0 < (Q.parts.erase B).card := by rw [card_erase_of_mem hb]; omega
    obtain ⟨A,hA⟩ := card_pos.mp hpos
    obtain ⟨hne',ha⟩ := mem_erase.mp hA
    obtain ⟨v,hv⟩ := Q.nonempty_of_mem_parts ha
    exact interior_three hg h6 (h6.simple hg hn) o B (Q.nonempty_of_mem_parts hb)
      ⟨v,mem_compl.mpr (disjoint_left.mp (Q.disjoint ha hb hne') hv)⟩
  have hu : (∑ B ∈ Q.parts, (border G B).card) ≤ 2 * P.card := border_sum_le P
  have hl := (sum_le_sum (s := Q.parts) hb).trans hu
  rw [sum_const,smul_eq_mul,hq,mul_comm] at hl
  exact hl

/-- No choice of the extra edge can use all the price left by
the tree. This holds with the same tree at each level. -/
theorem BalancedTest.tree_extra (h : BalancedTest g none r s w c ρ p x H)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V)) (o : V)
    {F : Finset E} (hF : Connected (interior g o) F)
    (hf : fee (interior g o) w ∅ = ∑ d ∈ F, w d) (f : E) :
    (∑ d ∈ insert f F, w d) ≤ 2/3 ∧
    ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
      3 * (insert f F ∩ P).card ≤ 2 * P.card := by
  letI : Nonempty V := ⟨o⟩
  let B := insert f F
  have ht (t : ℝ) (P : Finset E) (ht : 0 ≤ t) (hp : ∀ d, d ∈ P ↔ t < w d) :
      3 * (B ∩ P).card ≤ 2 * P.card := by
    by_cases hn' : P.Nonempty
    · have hr := extra_rank h hg h6 hn o ht hp hn'
      rw [tree_level (interior_connected hg o) hF hf ht hp] at hr
      have hs : B ∩ P ⊆ insert f (F ∩ P) := by
        intro d hd
        simp only [B,mem_inter,mem_insert] at hd ⊢
        tauto
      have hh := (card_le_card hs).trans (card_insert_le _ _)
      omega
    simp [not_nonempty_iff_eq_empty.mp hn']
  refine ⟨?_,ht⟩
  have hl := (level_sums h.prices.1 (fun d => (if d ∈ B then 3 else 0) - 2)
    (fun t h' => by
      let P := univ.filter fun d => t < w d
      have hle : 3 * ((B ∩ P).card : ℝ) ≤ 2 * P.card := by
        exact_mod_cast ht t P h' (by simp [P])
      change (∑ d ∈ P, ((if d ∈ B then 3 else 0 : ℝ) - 2)) ≤ 0
      rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_comm P B,
        sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      linarith only [hle])).1
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,← sum_mul,h.prices.2] at hl
  change (∑ d ∈ B, w d) ≤ _
  linarith only [hl]

#print axioms BalancedTest.tree_extra

end
end RailBridge.Paired
