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
    [Fintype V] [DecidableEq V] [Nonempty V]
    {G : E → V × V} {w : E → ℝ} {q : J → ℝ} {y : J → E → Bool}
    {H T : Finset E} {d : E}

theorem mean_connection_bound (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hq : q ∈ stdSimplex ℝ J) (Y : J → Finset E) (hc : Connected G (T ∪ H))
    (hh : ∀ j, 0 < q j → H ⊆ Y j) {α : ℝ}
    (hf : ∀ e ∈ T, (∑ j, if e ∈ Y j then 0 else q j) ≤ α) :
    (∑ j, q j * fee G w (Y j)) ≤ α * fee G w H := by
  obtain ⟨R,hr,_,_,_,a,ha,h₀,hs,hb⟩ := color_forest hall hw T hc
  have hu (j) : q j * fee G w (Y j) ≤ q j * ∑ e ∈ (Y j)ᶜ, a e := by
    rcases (hq.1 j).eq_or_lt with hz|hp
    · simp [← hz]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb (Y j)ᶜ)) hp.le
    apply fee_of_links hall
    intro z hz e he
    refine hz e ((mem_union.mp he).elim (fun h => hh j hp h) fun h => ?_)
    exact not_not.mp ((mem_sdiff.mp h).2 ∘ mem_compl.mpr)
  refine (sum_le_sum fun j _ => hu j).trans ?_
  rw [← hs,mul_sum]
  have eq (j) : (∑ e ∈ (Y j)ᶜ, a e) = ∑ e, if e ∈ Y j then 0 else a e := by
    rw [compl_eq_univ_sdiff,show univ \ Y j = univ.filter (· ∉ Y j) by ext; simp,
      sum_filter]
    simp [ite_not]
  simp only [eq,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases he : e ∈ R
  · have h := mul_le_mul_of_nonneg_right (hf e (hr he)) (ha e).1
    simpa only [sum_mul,ite_mul,zero_mul,mul_ite,mul_zero] using h
  simp [h₀ e he]

/-- The same bound applies with any extra set L of free edges. -/
theorem tree_fee_bound (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hq : q ∈ stdSimplex ℝ J) (hT : Connected G (insert d T))
    (hU : Connected G (Tᶜ.erase d))
    (hy : ∀ a, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ T then 1/2 else 2/3) (L : Finset E) :
    (∑ j, q j * ∑ b, fee G w (L ∪ color (y j) b)) ≤
      fee G w L / 3 + fee G w (insert d L) / 2 := by
  have hd (j) (hj : 0 < q j) : y j d = false := by
    by_contra hne
    have h := single_le_sum (s := univ) (f := fun i => if y i d then q i else 0)
      (fun i _ => by dsimp only; split <;> first | exact hq.1 i | exact le_rfl) (mem_univ j)
    rw [hy d] at h
    simp [Bool.eq_true_of_not_eq_false hne] at h
    exact (not_le.mpr hj) h
  have hu : (∑ j, q j * fee G w (L ∪ color (y j) true)) ≤ (1/3) * fee G w L := by
    refine mean_connection_bound hall hw hq (fun j => L ∪ color (y j) true)
      (connected_mono hU subset_union_left) (fun _ _ => subset_union_left) ?_
    intro e he
    obtain ⟨hne,hc⟩ := mem_erase.mp he
    by_cases hl : e ∈ L
    · simp [hl]
    have eq (j) : (if e ∈ L ∪ color (y j) true then 0 else q j) =
        q j - if y j e then q j else 0 := by cases h : y j e <;> simp [h,color,hl]
    simp only [eq,sum_sub_distrib,hq.2,hy,if_neg hne,if_neg (mem_compl.mp hc)]
    norm_num
  have ht : (∑ j, q j * fee G w (L ∪ color (y j) false)) ≤
      (1/2) * fee G w (insert d L) := by
    refine mean_connection_bound hall hw hq (fun j => L ∪ color (y j) false)
      (T := T) (connected_mono hT ?_) ?_ ?_
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact mem_union_right _ (mem_insert_self _ _)
      exact mem_union_left _ he
    · intro j hj e he
      rcases mem_insert.mp he with rfl|he
      · simp [color,hd j hj]
      exact mem_union_left _ he
    intro e he
    by_cases hl : e ∈ L
    · simp [hl]
    have eq (j) : (if e ∈ L ∪ color (y j) false then 0 else q j) =
        if y j e then q j else 0 := by cases h : y j e <;> simp [h,color,hl]
    simp only [eq,hy,he,if_true]
    split <;> norm_num
  simp only [Fintype.sum_bool,mul_add,sum_add_distrib]
  linarith

#print axioms tree_fee_bound
end
end RailBridge.Paired
