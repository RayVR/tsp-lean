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

/-- The same changes give credit in a row at the given prices
and in the number of repairs above each threshold. -/
theorem change_credit (hall : Connected G univ) (hw : ∀ d, 0 ≤ w d)
    (hF : Connected G F) (hf : fee G w ∅ = ∑ d ∈ F, w d)
    (h : ∀ b, Connected G (color x b ∪ H))
    (hm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e) (hq : q ∈ stdSimplex ℝ J)
    (hy : ∀ e, 0 < w e → (∑ j, if e ∈ Y j then q j else 0) =
      if e ∈ F then 2/3 else 1/3) :
    (∑ e ∈ H \ F, w e) ≤ 3 * ∑ j, q j * ((∑ e ∈ H \ Y j, w e) -
      ∑ b, fee G w (color x b ∪ Y j)) ∧
    ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ d, d ∈ P ↔ t < w d) →
      ((H ∩ (P \ F)).card : ℝ) ≤ 3 * ∑ j, q j * (((H ∩ (P \ Y j)).card : ℝ) -
        ∑ b, (repairRank G (color x b) (P \ Y j) : ℝ)) := by
  obtain ⟨R,hr,hc,hrm⟩ := tree_choice hall hw hF hf x
  have he : (∑ e ∈ R, w e) = ∑ e ∈ H, w e := le_antisymm (hrm H h) (hm R hc)
  have h0 (d) (hd : ¬0 < w d) : w d = 0 := le_antisymm (not_lt.mp hd) (hw d)
  constructor
  · have ha := change_remainder hq hy w h0 H
    have hb := change_remainder hq hy w h0 R
    rw [sdiff_eq_empty_iff_subset.mpr hr,sum_empty,he] at hb
    have hle := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (free_repair_le hall hc (Y j) w) (hq.1 j)
    simp only [mul_sub,sum_sub_distrib]
    linarith only [ha,hb,hle]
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
  rw [sdiff_eq_empty_iff_subset.mpr hr,sum_empty] at hb
  simp only [hs,hu,he'] at ha hb
  have hle := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (show (∑ b, (repairRank G (color x b) (P \ Y j) : ℝ)) ≤ ((R ∩ (P \ Y j)).card : ℝ) by
      exact_mod_cast repair_rank_pair_le hall hc (P \ Y j)) (hq.1 j)
  simp only [mul_sub,sum_sub_distrib]
  linarith only [ha,hb,hle]

#print axioms change_credit

end
end RailBridge.Paired
