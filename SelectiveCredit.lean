import ChangeMean

/-!
# The credit from two minimum repairs of the same row

For two colorings, make one class of each coloring free.
Add the four connection costs for all choices of these classes.
The sum is symmetric and cannot exceed either repair cost.
A lower frequency on an edge of just one repair gives a strict saving.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E W J : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    [Nonempty W] [Fintype J] {G : E → W × W} {w : E → ℝ} {x : E → Bool}
    {α : ℝ} {d : E} {S H R : Finset E} {q : J → ℝ} {y : J → E → Bool}

omit [Fintype W] [DecidableEq W] [Nonempty W] in
/-- The two complementary changes give the same total cost as the
two classes of the new coloring. The latter expression is symmetric. -/
theorem complementary_cost (L : Finset E → ℝ) (x z : E → Bool) :
    (∑ c, ∑ b, L (color x b ∪ color (fun e => x e ^^ z e) c)) =
      ∑ c, ∑ b, L (color x b ∪ color z c) := by
  have he (b c : Bool) :
      color x b ∪ color (fun e => x e ^^ z e) c = color x b ∪ color z ((!b) ^^ c) := by
    ext e
    cases hx : x e <;> cases hz : z e <;> cases b <;> cases c <;> simp [color,hx,hz]
  simp only [he,Fintype.sum_bool,Bool.not_true,Bool.not_false,Bool.false_xor,
    Bool.true_xor]
  ring

private theorem selective_remainder
    (hy : ∀ a, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ S then α else 2/3)
    (v : E → ℝ) (D : Finset E) :
    3 * (∑ j, q j * ∑ e ∈ D \ color (y j) false, v e) =
      2 * (∑ e ∈ D, v e) - (2 - 3*α) * (∑ e ∈ D ∩ S, v e) -
        (if d ∈ D then (if d ∈ S then 3*α else 2) * v d else 0) := by
  have hf (j) : (∑ e ∈ D \ color (y j) false, v e) =
      ∑ e ∈ D, if y j e then v e else 0 := by
    rw [← sum_filter]
    congr 1
    ext e
    cases he : y j e <;> simp [he,color]
  have hd : (if d ∈ D then (if d ∈ S then 3*α else 2) * v d else 0) =
      ∑ a ∈ D, if d = a then (if d ∈ S then 3*α else 2) * v d else 0 := by
    simp
  rw [hd,← filter_mem_eq_inter,sum_filter]
  simp only [hf,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have ha (j) : 3 * (q j * (if y j e then v e else 0)) =
      3 * (if y j e then q j else 0) * v e := by split <;> ring
  simp only [ha,← sum_mul,← mul_sum,hy]
  by_cases he : e = d
  · subst e
    by_cases ht : d ∈ S <;> simp [ht]
    ring
  simp only [if_neg he,if_neg (Ne.symm he)]
  split <;> ring

private theorem two_repair_bound (hα : 0 ≤ α) (hq : q ∈ stdSimplex ℝ J)
    (hy : ∀ a, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ S then α else 2/3)
    (hd : d ∈ R → d ∈ H)
    (v : E → ℝ) (hv : ∀ a, 0 ≤ v a) (he : (∑ a ∈ R, v a) = ∑ a ∈ H, v a)
    (L : Finset E → ℝ)
    (h₁ : ∀ A, (∑ b, L (color x b ∪ A)) ≤ ∑ a ∈ R \ A, v a)
    (h₂ : ∀ A, (∑ b, L (color x b ∪ A)) ≤ ∑ a ∈ H \ A, v a) :
    (2 - 3*α) * (∑ a ∈ H ∩ S, v a) - (2 - 3*α) * (∑ a ∈ R ∩ S, v a) ≤ 3 * ∑ j, q j * ((∑ a ∈ H, v a) -
      ∑ c, ∑ b, L (color x b ∪ color (y j) c)) := by
  have hl (j) : (∑ e ∈ R \ color (y j) false, v e) - (∑ e ∈ H \ color (y j) false, v e) ≤
      (∑ a ∈ H, v a) - ∑ c, ∑ b, L (color x b ∪ color (y j) c) := by
    have opp : (∑ c, ∑ e ∈ R \ color (y j) c, v e) = ∑ e ∈ R, v e :=
      opposite_sum R (y j) v
    rw [Fintype.sum_bool,he] at opp
    rw [Fintype.sum_bool]
    linarith only [opp,h₁ (color (y j) true),h₂ (color (y j) false)]
  have hh := selective_remainder hy v H
  have hh' := selective_remainder hy v R
  rw [he] at hh'
  have hh'' : (if d ∈ R then (if d ∈ S then 3*α else 2) * v d else 0) ≤
      (if d ∈ H then (if d ∈ S then 3*α else 2) * v d else 0) := by
    by_cases ha : d ∈ R
    · simp [ha,hd ha]
    rw [if_neg ha]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by positivity) (hv d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hl j) (hq.1 j)) (by norm_num))
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hh,hh',hh'']

/-- A drop in frequency inside the first repair and outside
the second gives a credit in proportion to the drop. The same
rows give this fraction of the count at every price level. -/
theorem selective_credit (hα : 0 ≤ α) (hall : Connected G univ)
    (hc : ∀ b, Connected G (color x b ∪ R))
    (hrm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ R, w e) ≤ ∑ e ∈ D, w e)
    (h : ∀ b, Connected G (color x b ∪ H))
    (hm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e)
    (hd : d ∈ R → d ∈ H)
    (hq : q ∈ stdSimplex ℝ J) (hw : ∀ a, 0 ≤ w a)
    (hy : ∀ a, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ S then α else 2/3) :
    (2 - 3*α) * (∑ a ∈ H ∩ S, w a) - (2 - 3*α) * (∑ a ∈ R ∩ S, w a) ≤
      3 * ∑ j, q j * ((∑ a ∈ H, w a) -
      ∑ c, ∑ b, fee G w (color x b ∪ color (y j) c)) ∧
    ∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ a, a ∈ P ↔ t < w a) →
      (2 - 3*α) * ((H ∩ S ∩ P).card : ℝ) - (2 - 3*α) * ((R ∩ S ∩ P).card : ℝ) ≤
        3 * ∑ j, q j * (((H ∩ P).card : ℝ) -
        ∑ c, ∑ b, (repairRank G (color x b ∪ color (y j) c) P : ℝ)) := by
  refine ⟨two_repair_bound hα hq hy hd w hw (le_antisymm (hrm _ h) (hm _ hc)) (fee G w)
    (fun A => free_repair_le hall hc A w) (fun A => free_repair_le hall h A w),?_⟩
  intro t P ht hp
  let v (a : E) : ℝ := if a ∈ P then 1 else 0
  let L (A : Finset E) : ℝ := repairRank G A P
  have hv (a) : 0 ≤ v a := ite_nonneg zero_le_one le_rfl
  have hs' (D : Finset E) : (∑ e ∈ D, v e) = ((D ∩ P).card : ℝ) := by
    simp [v,← sum_filter,filter_mem_eq_inter]
  have he : (∑ a ∈ R, v a) = ∑ a ∈ H, v a := by
    rw [hs',hs',← minimum_repair_level hall ht hp hc hrm,minimum_repair_level hall ht hp h hm]
  have hl (D) (hh : ∀ b, Connected G (color x b ∪ D)) (A : Finset E) :
      (∑ b, L (color x b ∪ A)) ≤ ∑ a ∈ D \ A, v a := by
    have heq (B) : L (B ∪ A) = (repairRank G B (P \ A) : ℝ) := by
      unfold L
      rw [repairRank_eq_fee hall,repairRank_eq_fee hall]
      congr 1
      ext a
      simp only [mem_union,mem_compl,mem_sdiff]
      tauto
    simp only [heq,hs']
    rw [show (D \ A) ∩ P = D ∩ (P \ A) by ext; simp only [mem_inter,mem_sdiff]; tauto]
    exact_mod_cast repair_rank_pair_le hall hh (P \ A)
  have hh := two_repair_bound hα hq hy hd v hv he L (hl _ hc) (hl _ h)
  simp only [hs'] at hh
  exact hh

#print axioms complementary_cost
#print axioms selective_credit
end
end RailBridge.Paired
