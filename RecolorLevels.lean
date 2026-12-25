import RepairChoices

/-!
# The total repair credit of individual edges

At each price level, a critical edge of a row gives one of two
payments. Either its own price enters the repair or the credit
for that edge is above the level. Sum the inequalities on the
same price scale as the repair budget.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

omit [DecidableEq E] in
/-- Strict domination of the counts at all nonempty levels implies
a strict inequality of the total prices. -/
private theorem total_from_counts (hw : w ∈ stdSimplex ℝ E) (hp : ∀ i, 0 ≤ p i)
    (a : I → E → ℝ) (ha : ∀ i e, 0 ≤ a i e) (β : ℝ)
    (ht : ∀ t : ℝ, 0 ≤ t → ∀ P : Finset E, (∀ e, e ∈ P ↔ t < w e) → P.Nonempty →
      β * P.card < ∑ i, p i * (univ.filter (fun e => t < a i e)).card) :
    β < ∑ i, p i * ∑ e, a i e := by
  classical
  let b : E ⊕ (I × E) → ℝ := Sum.elim w (fun z => a z.1 z.2)
  let f : E ⊕ (I × E) → ℝ := Sum.elim (fun _ => β) (fun z => -p z.1)
  have hb (z) : 0 ≤ b z := by
    cases z
    · exact hw.1 _
    exact ha _ _
  have he (t : ℝ) : (∑ z ∈ univ.filter (fun z => t < b z), f z) =
      β * (univ.filter (fun e => t < w e)).card -
        ∑ i, p i * (univ.filter (fun e => t < a i e)).card := by
    rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [b,f,Sum.elim_inl,Sum.elim_inr,← sum_filter,sum_const,nsmul_eq_mul,mul_neg,
      sum_neg_distrib,sub_eq_add_neg]
    congr 1
    · exact mul_comm _ _
    exact congrArg Neg.neg (sum_congr rfl fun i _ => mul_comm _ _)
  have hlt (t : ℝ) (ht' : 0 ≤ t) (hne : (univ.filter fun e => t < w e).Nonempty) :
      (∑ z ∈ univ.filter (fun z => t < b z), f z) < 0 := by
    rw [he]
    exact sub_neg.mpr (ht t ht' _ (by simp) hne)
  have hl (t : ℝ) (ht' : 0 ≤ t) : (∑ z ∈ univ.filter (fun z => t < b z), f z) ≤ 0 := by
    by_cases hne : (univ.filter fun e => t < w e).Nonempty
    · exact (hlt t ht' hne).le
    rw [he,not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero,mul_zero]
    exact sub_nonpos.mpr (sum_nonneg fun i _ => mul_nonneg (hp _) (Nat.cast_nonneg _))
  have hne : (univ.filter fun e => 0 < w e).Nonempty := by
    by_contra hn
    have hz (e) := le_antisymm (not_lt.mp fun h => hn ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (hw.1 e)
    simpa [hz] using hw.2
  have hu : (∑ z, b z * f z) < 0 :=
    lt_of_not_ge fun h => (hlt 0 le_rfl hne).ne ((level_sums hb f hl).2 h 0 le_rfl)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hu
  simp only [b,f,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib,← sum_mul,
    hw.2,one_mul] at hu
  simp only [mul_comm _ (p _)] at hu
  linarith

namespace BalancedTest
variable (h : BalancedTest g u r s w c ρ p x H)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (o : Rest u) (hs : ∀ v, v ≠ u → ∃ d ∈ star g v, ∃ e ∈ star g v, 2/3 ≤ sep p x d e)
include h hg h6 hn o hs

/-- At each nonempty level the mean number of alternatives is
strictly larger than the mean number of repairs. -/
theorem credit_count {t : ℝ} (ht : 0 ≤ t) {P : Finset E} (hP : ∀ d, d ∈ P ↔ t < w d)
    (hne : P.Nonempty) :
    let G := interior (rootGraph u g) o
    (2 * ρ - 1/6) * P.card < ∑ i, p i * (univ.filter fun d =>
      t < (∑ e ∈ H i \ {d}, w e) - ∑ b, fee G w (color (x i) b ∪ {d})).card := by
  intro G
  have h₄ : 4 ≤ Fintype.card (Option (Rest u)) := by
    rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]
  have hA := root_quartic u hg
  have hall : Connected G univ := interior_connected hA o
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  have hl := h.relabel_root.level_critical hA (root_six u h6) h₄ o (by
    intro v
    rw [live_root_star]
    exact hs v.val v.property) ht hP hne
  let B (i : I) (d : E) := (∑ e ∈ H i \ {d}, w e) - ∑ b, fee G w (color (x i) b ∪ {d})
  have hi (i) : p i * (criticalEdges G (x i) P).card ≤
      p i * (univ.filter (fun d => t < B i d)).card + p i * (H i ∩ P).card := by
    rcases (h.mass.1 i).eq_or_lt with hz|hi
    · simp [← hz]
    have hsub : criticalEdges G (x i) P ⊆
        (univ.filter (fun d => t < B i d)) ∪ (H i ∩ P) := by
      intro d hd
      by_cases hm : d ∈ H i
      · exact mem_union_right _ (mem_inter.mpr ⟨hm,(mem_filter.mp hd).1⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        (h.critical_credit hall hc hi ht hP).mp (mem_sdiff.mpr ⟨hd,hm⟩)⟩)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hi.le
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have htotal := hl.trans_le (sum_le_sum (s := univ) fun i _ => hi i)
  rw [sum_add_distrib,count_repairs,
    sum_congr rfl (fun d hd => h.paid d (ht.trans_lt ((hP d).mp hd))),
    sum_const,nsmul_eq_mul] at htotal
  unfold B at htotal
  linarith only [htotal]

/-- The credits for individual edges total more than the repair
rate. The edges alone need not give legal changes of color. -/
theorem total_credit :
    let G := interior (rootGraph u g) o
    2 * ρ - 1/6 < ∑ d, ∑ i, p i * ((∑ e ∈ H i \ {d}, w e) -
      ∑ b, fee G w (color (x i) b ∪ {d})) := by
  intro G
  have hA := root_quartic u hg
  have hall : Connected G univ := interior_connected hA o
  have hr (i b) : Connected G (color (x i) b ∪ H i) := (rootGraph_away.mpr (h.away i b)).interior o
  let B (i : I) (d : E) := (∑ e ∈ H i \ {d}, w e) - ∑ b, fee G w (color (x i) b ∪ {d})
  have hB (i d) : 0 ≤ B i d := sub_nonneg.mpr (free_repair_le hall (hr i) _ _)
  rw [sum_comm]
  simp only [← mul_sum]
  exact total_from_counts h.prices h.mass.1 B hB _
    (fun _ ht _ hp hn' => h.credit_count hg h6 hn o hs ht hp hn')

end BalancedTest

#print axioms BalancedTest.credit_count
#print axioms BalancedTest.total_credit

end
end RailBridge.Paired
