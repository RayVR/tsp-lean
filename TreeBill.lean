import TreeRates
import RecolorPrice

/-!
# A direct upper bound on the mean repair cost

A color that contains each edge of a connected set with probability
at least p needs at most a fraction 1 - p of the minimum tree cost
in expectation. Edges present with certainty can be free first.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E J : Type} [Fintype E] [DecidableEq E] [Fintype J]
    {G : E → V × V} {w : E → ℝ} {q : J → ℝ} {y : J → E → Bool}
    {H T : Finset E} {d : E}

/-- If each edge of T is absent with probability at most α, the
mean saving from free access to T is at most α times the saving
when none of the random edges are available. -/
theorem mean_fee_layer (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hq : q ∈ stdSimplex ℝ J) (Y : J → Finset E) (H T : Finset E) {α : ℝ}
    (hf : ∀ e ∈ T, (∑ j, if e ∈ Y j then 0 else q j) ≤ α) :
    (∑ j, q j * fee G w (H ∪ Y j)) ≤
      (∑ j, q j * fee G w (H ∪ T ∪ Y j)) + α * (fee G w H - fee G w (H ∪ T)) := by
  obtain ⟨a,ha,h₀,hs,hb⟩ := fee_marginals hall hw H T
  have hu (j) : fee G w (H ∪ Y j) - fee G w (H ∪ T ∪ Y j) ≤
      ∑ e ∈ (Y j)ᶜ, a e := by
    have h₁ := fee_union (w := w) hall (H ∪ (T ∩ Y j)) (H ∪ T) (Y j)
      (union_subset_union Subset.rfl inter_subset_left)
    rw [union_assoc,union_eq_right.mpr (show T ∩ Y j ⊆ Y j from inter_subset_right)] at h₁
    have h₂ := hb (T ∩ Y j) inter_subset_left
    have he : ∑ e ∈ T ∩ Y j, a e = ∑ e ∈ Y j, a e :=
      sum_subset inter_subset_right fun e he h => h₀ e fun ht => h (mem_inter.mpr ⟨ht,he⟩)
    have h₃ := sum_add_sum_compl (Y j) a
    rw [he] at h₂
    linarith
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  simp only [← mul_sub]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (hq.1 j)).trans ?_
  rw [← hs,mul_sum]
  have eq (j) : (∑ e ∈ (Y j)ᶜ, a e) = ∑ e, if e ∈ Y j then 0 else a e := by
    rw [compl_eq_univ_sdiff,show univ \ Y j = univ.filter (· ∉ Y j) by ext; simp,
      sum_filter]
    simp [ite_not]
  simp only [eq,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases he : e ∈ T
  · have h := mul_le_mul_of_nonneg_right (hf e he) (ha e).1
    simpa only [sum_mul,ite_mul,zero_mul,mul_ite,mul_zero] using h
  simp [h₀ e he]

private theorem mean_connection_bound (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hq : q ∈ stdSimplex ℝ J) (Y : J → Finset E) (hc : Connected G (H ∪ T))
    {α : ℝ} (hf : ∀ e ∈ T, (∑ j, if e ∈ Y j then 0 else q j) ≤ α) :
    (∑ j, q j * fee G w (H ∪ Y j)) ≤ α * fee G w H := by
  have h (j) : fee G w (H ∪ T ∪ Y j) = 0 := fee_zero (connected_mono hc subset_union_left) hw
  simpa only [fee_zero hc hw,h,mul_zero,sum_const_zero,zero_add,sub_zero] using
    mean_fee_layer hall hw hq Y H T hf

/-- A third frequency may occur on the protected edges B of T.
Only the price to reconnect T without those edges enters the bound. -/
theorem tree_fee_bound (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hq : q ∈ stdSimplex ℝ J) (hT : Connected G (insert d T))
    {A B : Finset E} (hA : insert d T ⊆ A) (hU : Connected G (A \ insert d T))
    (hy : ∀ a ∈ A, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ T \ B then 1/2 else 2/3) (L : Finset E) :
    (∑ j, q j * ∑ b, fee G w (L ∪ color (y j) b)) ≤
      fee G w L / 3 + fee G w (insert d L) / 2 +
      fee G w (insert d L ∪ (T \ B)) / 6 := by
  have hd (j) (hj : 0 < q j) : y j d = false := by
    by_contra hne
    have h := single_le_sum (s := univ) (f := fun i => if y i d then q i else 0)
      (fun i _ => by dsimp only; split <;> first | exact hq.1 i | exact le_rfl) (mem_univ j)
    rw [hy d (hA (mem_insert_self _ _))] at h
    simp [Bool.eq_true_of_not_eq_false hne] at h
    exact (not_le.mpr hj) h
  have hu : (∑ j, q j * fee G w (L ∪ color (y j) true)) ≤ (1/3) * fee G w L := by
    refine mean_connection_bound hall hw hq (fun j => color (y j) true)
      (connected_mono hU subset_union_right) ?_
    intro e he
    obtain ⟨ha,hne⟩ := mem_sdiff.mp he
    rw [mem_insert,not_or] at hne
    have eq (j) : (if e ∈ color (y j) true then 0 else q j) =
        q j - if y j e then q j else 0 := by cases h : y j e <;> simp [h,color]
    simp only [eq,sum_sub_distrib,hq.2,hy e ha,if_neg hne.1,mem_sdiff,hne.2,false_and,ite_false]
    norm_num
  let Y (j) := color (y j) false
  have eq (e) (he : e ∈ T) :
      (∑ j, if e ∈ Y j then 0 else q j) =
        if e = d then 0 else if e ∈ T \ B then 1/2 else 2/3 := by
    refine Eq.trans ?_ (hy e (hA (mem_insert_of_mem he)))
    exact sum_congr rfl fun j _ => by cases h : y j e <;> simp [Y,color,h]
  have hl := mean_fee_layer hall hw hq Y (insert d L) (T \ B) (α := 1/2) (by
    intro e he
    rw [eq e (mem_sdiff.mp he).1,if_pos he]
    split <;> norm_num)
  have hc : Connected G (insert d L ∪ (T \ B) ∪ T) := by
    apply connected_mono hT
    intro e he
    simp only [mem_insert] at he
    rcases he with rfl|h
    · simp
    simp [h]
  have ht := mean_connection_bound hall hw hq Y hc (α := 2/3) (by
    intro e he
    rw [eq e he]
    split_ifs <;> norm_num)
  have hz (j) : q j * fee G w (L ∪ color (y j) false) =
      q j * fee G w (insert d L ∪ Y j) := by
    rcases (hq.1 j).eq_or_lt with he|hp
    · simp [← he]
    have hm : d ∈ Y j := by simp [Y,color,hd j hp]
    rw [insert_union,insert_eq_of_mem (mem_union_right L hm)]
  simp only [Fintype.sum_bool,mul_add,sum_add_distrib,hz]
  linarith only [hu,ht,hl]

#print axioms tree_fee_bound
end
end RailBridge.Paired
