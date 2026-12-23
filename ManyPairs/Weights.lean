import ManyPairs.Contraction

/-!
# Restore the costs of the contracted edges

An edge outside the test needs at most two copies. Charge four times its price
above its allowance in the bound on three times the walk cost.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] in
private theorem charge_outside (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (P X F : Finset E) :
    (∑ e ∈ X, w e) + 2 * (∑ e ∈ F \ X, w e) ≤
      ((∑ e ∈ X ∩ P, w e) + 2 * ∑ e ∈ F ∩ P, w e) + 2 * ∑ e ∈ univ \ P, w e := by
  have split_price (A : Finset E) :
      (∑ e ∈ A, w e) = (∑ e ∈ A \ P, w e) + ∑ e ∈ A ∩ P, w e := by
    rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have hn : 0 ≤ ∑ e ∈ X \ P, w e := sum_nonneg fun e _ => hw e
  have hpaid : (∑ e ∈ (F \ X) ∩ P, w e) ≤ ∑ e ∈ F ∩ P, w e :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_inter sdiff_subset (Subset.refl _))
      (fun e _ _ => hw e)
  have hfree : (∑ e ∈ X \ P, w e) + (∑ e ∈ (F \ X) \ P, w e) ≤
      ∑ e ∈ univ \ P, w e := by
    have hd : Disjoint (X \ P) ((F \ X) \ P) :=
      disjoint_left.mpr fun e he hf =>
        (mem_sdiff.mp (mem_sdiff.mp hf).1).2 (mem_sdiff.mp he).1
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
        (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))) (fun e _ _ => hw e)
  linarith only [split_price X,split_price (F \ X),hn,hpaid,hfree]

/-- The two terms in the alternative cover contraction and the search on the quotient.
An edge priced at least b supplies the reserve even if the contraction leaves one vertex. -/
theorem four_price_walk (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (w z : E → ℝ) {b t : ℝ} (hb : 0 ≤ b) (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e)
    (ht : t ≤ 2*b) (hr : t = 0 ∨ ∃ e, b ≤ w e)
    (h : ∀ e, 4 * w e ≤ z e ∨
      (b ≤ w e + z e ∧ (2 * w e ≤ 2 * b + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap)))) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + t ≤ 2 * (∑ e, w e) + ∑ e, z e := by
  let P := univ.filter fun e => b ≤ w e + z e
  have hlo (e) (he : e ∈ P) : b ≤ w e + z e := (mem_filter.mp he).2
  have hhi (e) (_ : e ∈ P) :
      2 * w e ≤ 2*b + z e ∨ ∃ d, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap) := by
    rcases h e with ha|ha
    · left
      linarith only [ha,hw e,hb]
    exact ha.2
  have hcst : 4 * (∑ e ∈ univ \ P, w e) ≤ ∑ e ∈ univ \ P, z e := by
    rw [mul_sum]
    exact sum_le_sum fun e he => (h e).resolve_right fun hi =>
      (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,hi.1⟩)
  have hwP : (∑ e ∈ univ \ P, w e) + (∑ e ∈ P, w e) = ∑ e, w e :=
    sum_sdiff (subset_univ P)
  have hzP : (∑ e ∈ univ \ P, z e) + (∑ e ∈ P, z e) = ∑ e, z e :=
    sum_sdiff (subset_univ P)
  by_cases hfree : Connected g (univ \ P)
  · have ht' : t ≤ 2 * ∑ e ∈ P, w e := by
      rcases hr with rfl|⟨e,he⟩
      · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => hw i)
      have heP : e ∈ P := mem_filter.mpr ⟨mem_univ _,by linarith only [he,hz e]⟩
      exact ht.trans (mul_le_mul_of_nonneg_left
        (he.trans (single_le_sum (fun i _ => hw i) heP)) (by norm_num))
    refine ⟨∅,univ \ P,fun _ => by simp,by simpa using hfree,?_⟩
    rw [sum_empty]
    linarith only [ht',hcst,hwP,hzP,sum_nonneg (s := P) fun i _ => hz i]
  obtain ⟨X,F,he,hs,hcost⟩ := contracted_cost hc P w z hb hw hz hlo hhi
  rw [if_neg hfree] at hcost
  refine ⟨X,F \ X,he,?_,?_⟩
  · rwa [union_sdiff_self_eq_union]
  linarith only [ht,hcst,hwP,hzP,hcost,charge_outside w hw P X F]

#print axioms four_price_walk

end
end RailBridge.Paired
