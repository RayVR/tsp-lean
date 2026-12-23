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

/-- On the search edges, the two alternatives cover contraction and the search on the quotient.
An edge outside the search can supply credit. -/
theorem four_price_walk (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (A : Finset E) (ha : Connected g A)
    (w z : E → ℝ) {b t : ℝ} (hb : 0 ≤ b) (hw : ∀ e, 0 ≤ w e) (hz : ∀ e ∈ A, 0 ≤ z e)
    (ht : t ≤ 2*b) (hr : t = 0 ∨ ∃ e, b ≤ w e)
    (h : ∀ e ∈ A, 4 * w e ≤ z e ∨
      (b ≤ w e + z e ∧ (2 * w e ≤ 2 * b + z e ∨ ∃ d ∈ A, d ≠ e ∧
        (g d = g e ∨ g d = (g e).swap))))
    (hout : ∀ e ∉ A, 2*b ≤ w e + z e) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + t ≤ 2 * (∑ e, w e) + ∑ e, z e := by
  let P := univ.filter fun e => b ≤ w e + z e
  have hlo (e) (he : e ∈ P) : (if e ∈ A then b else 2*b) ≤ w e + z e := by
    split
    · exact (mem_filter.mp he).2
    exact hout e ‹e ∉ A›
  have hhi (e) (_ : e ∈ P) (he : e ∈ A) :
      2 * w e ≤ 2*b + z e ∨ ∃ d ∈ A, d ≠ e ∧ (g d = g e ∨ g d = (g e).swap) := by
    rcases h e he with hi|hi
    · left
      linarith only [hi,hw e,hb]
    exact hi.2
  have hcst : 4 * (∑ e ∈ univ \ P, w e) ≤ ∑ e ∈ univ \ P, z e := by
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have hn : ¬b ≤ w e + z e := fun hi =>
      (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have heA : e ∈ A := by
      by_contra hne
      exact hn (le_trans (by linarith only [hb]) (hout e hne))
    exact (h e heA).resolve_right (fun hi => hn hi.1)
  have hwP : (∑ e ∈ univ \ P, w e) + (∑ e ∈ P, w e) = ∑ e, w e :=
    sum_sdiff (subset_univ P)
  have hzP : (∑ e ∈ univ \ P, z e) + (∑ e ∈ P, z e) = ∑ e, z e :=
    sum_sdiff (subset_univ P)
  by_cases hfree : Connected g (univ \ P)
  · have hpos (e) (he : e ∈ P) : 0 ≤ 2*w e + z e := by
      have hle : b ≤ w e + z e := (mem_filter.mp he).2
      linarith only [hle,hw e,hb]
    have ht' : t ≤ 2 * (∑ e ∈ P, w e) + ∑ e ∈ P, z e := by
      rw [mul_sum,← sum_add_distrib]
      rcases hr with rfl|⟨e,he⟩
      · exact sum_nonneg hpos
      have hle : b ≤ w e + z e := by
        by_cases hm : e ∈ A
        · linarith only [he,hz e hm]
        linarith only [hout e hm,hb]
      refine le_trans ?_ (single_le_sum hpos (mem_filter.mpr ⟨mem_univ _,hle⟩ : e ∈ P))
      linarith only [he,hle,ht]
    refine ⟨∅,univ \ P,fun _ => by simp,by simpa using hfree,?_⟩
    rw [sum_empty]
    linarith only [ht',hcst,hwP,hzP]
  obtain ⟨X,F,he,hs,hcost⟩ := contracted_search_cost hc P A ha w z hb hw hz hlo hhi
  rw [if_neg hfree] at hcost
  refine ⟨X,F \ X,he,?_,?_⟩
  · rwa [union_sdiff_self_eq_union]
  linarith only [ht,hcst,hwP,hzP,hcost,charge_outside w hw P X F]

#print axioms four_price_walk


end
end RailBridge.Paired
