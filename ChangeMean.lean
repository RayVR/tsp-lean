import TreeChoices
import InteriorChanges
import WeakGap

/-!
# One distribution of even changes for all optimal rows

Change each edge of a minimum tree with probability two thirds.
Use one third elsewhere. A cheapest repair inside the tree leaves
only a third of its price unpaid by the change. The original repair
leaves an extra third on its edges outside the tree.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E W J : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    [Nonempty W] [Fintype J] {G : E → W × W} {w : E → ℝ} {x : E → Bool}
    {H F : Finset E} {q : J → ℝ} {Y : J → Finset E}

omit [Fintype E] in
/-- Cost left on a set D after the changes. -/
theorem change_remainder (hq : q ∈ stdSimplex ℝ J)
    (hy : ∀ e, 0 < w e → (∑ j, if e ∈ Y j then q j else 0) =
      if e ∈ F then 2/3 else 1/3)
    (v : E → ℝ) (hv : ∀ e, ¬0 < w e → v e = 0) (D : Finset E) :
    3 * (∑ j, q j * ∑ e ∈ D \ Y j, v e) =
      (∑ e ∈ D, v e) + ∑ e ∈ D \ F, v e := by
  have hd (A) : (∑ e ∈ D \ A, v e) = ∑ e ∈ D, (v e - if e ∈ A then v e else 0) := by
    rw [show D \ A = D.filter (fun d => d ∉ A) by ext; simp, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ∈ A <;> simp [h]
  simp only [hd,mul_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : 0 < w e
  · simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_mul,hq.2,one_mul]
    have ha (j) : (if e ∈ Y j then 3 * (q j * v e) else 0) =
        3 * (if e ∈ Y j then q j else 0) * v e := by split <;> ring
    simp only [ha,← sum_mul,← mul_sum,hy e he,hq.2]
    split <;> ring
  simp [hv e he]

/-- The set F changes with the higher probability. Let B contain F.
If the second repair uses only original repairs off F and lies in B,
its savings include a third of the original repair price off B. -/
theorem change_credit (hall : Connected G univ) (hw : ∀ d, 0 ≤ w d)
    {R B : Finset E} (hf : F ⊆ B) (hr : R \ F ⊆ H ∩ B)
    (hc : ∀ b, Connected G (color x b ∪ R))
    (hrm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ R, w e) ≤ ∑ e ∈ D, w e)
    (h : ∀ b, Connected G (color x b ∪ H))
    (hm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e) (hq : q ∈ stdSimplex ℝ J)
    (hy : ∀ e, 0 < w e → (∑ j, if e ∈ Y j then q j else 0) =
      if e ∈ F then 2/3 else 1/3) :
    (∑ e ∈ H \ B, w e) ≤ 3 * ∑ j, q j * ((∑ e ∈ H \ Y j, w e) -
      ∑ b, fee G w (color x b ∪ Y j)) ∧
    ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
      ((H ∩ (P \ B)).card : ℝ) ≤ 3 * ∑ j, q j * (((H ∩ (P \ Y j)).card : ℝ) -
        ∑ b, (repairRank G (color x b) (P \ Y j) : ℝ)) := by
  have hd : Disjoint (H \ B) (R \ F) :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he).2 (mem_inter.mp (hr he')).2
  have hs' : (H \ B) ∪ (R \ F) ⊆ H \ F := by
    refine union_subset (sdiff_subset_sdiff Subset.rfl hf) ?_
    exact fun e he => mem_sdiff.mpr ⟨(mem_inter.mp (hr he)).1,(mem_sdiff.mp he).2⟩
  have ht' (v : E → ℝ) (hv : ∀ d, 0 ≤ v d) :
      (∑ e ∈ H \ B, v e) + ∑ e ∈ R \ F, v e ≤ ∑ e ∈ H \ F, v e := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hs' fun e _ _ => hv e
  have he : (∑ e ∈ R, w e) = ∑ e ∈ H, w e := le_antisymm (hrm H h) (hm R hc)
  have h0 (d) (hd : ¬0 < w d) : w d = 0 := le_antisymm (not_lt.mp hd) (hw d)
  constructor
  · have ha := change_remainder hq hy w h0 H
    have hb := change_remainder hq hy w h0 R
    rw [he] at hb
    have hle := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (free_repair_le hall hc (Y j) w) (hq.1 j)
    simp only [mul_sub,sum_sub_distrib]
    linarith only [ha,hb,hle,ht' w hw]
  intro t P ht hp
  let v (d : E) : ℝ := if d ∈ P then 1 else 0
  have hv (d) (hd : ¬0 < w d) : v d = 0 :=
    if_neg fun h' => hd (ht.trans_lt ((hp _).mp h'))
  have he' : (R ∩ P).card = (H ∩ P).card := by
    rw [← minimum_repair_level hall ht hp hc hrm,minimum_repair_level hall ht hp h hm]
  have hs (D : Finset E) : (∑ e ∈ D, v e) = ((D ∩ P).card : ℝ) := by
    simp [v,← sum_filter,filter_mem_eq_inter]
  have hu (A B : Finset E) : (A \ B) ∩ P = A ∩ (P \ B) := by
    ext
    simp only [mem_sdiff,mem_inter]
    tauto
  have ha := change_remainder hq hy v hv H
  have hb := change_remainder hq hy v hv R
  have hb' := ht' v (fun _ => ite_nonneg zero_le_one le_rfl)
  simp only [hs,hu,he'] at ha hb hb'
  have hle := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (show (∑ b, (repairRank G (color x b) (P \ Y j) : ℝ)) ≤ ((R ∩ (P \ Y j)).card : ℝ) by
      exact_mod_cast repair_rank_pair_le hall hc (P \ Y j)) (hq.1 j)
  simp only [mul_sub,sum_sub_distrib]
  linarith only [ha,hb,hb',hle]

#print axioms change_credit

end
end RailBridge.Paired
