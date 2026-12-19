import BridgeSquarePoint

/-!
# Signed prices for square choices

Use the edges of a two-edge-connected multigraph on the quotient.
Include each edge with a negative price. Only a bridge needs a full switch.
A bridge in this larger support needs two copies in the initial multigraph
unless its price is negative.
-/

namespace FundamentalMatch

open Finset FractionalCuts RailBridge

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hv hw

omit [DecidableEq F] in
theorem bridge_square_price
    (hn : 3 ≤ Fintype.card W) (r : W) (a : I → ℝ) (hu : ∀ i, a i ≤ 1/2)
    (hprice : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1/2 ∨ b i = 1) ∧
        (∀ g : F → Bool, (∃ x y, g x ≠ g y) →
          1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then b i else 0) ∧
        (∑ i, b i * w i) ≤ ∑ i, a i * w i)
    (w : I → ℝ) :
    ∃ t : I → ℝ, (∀ i, t i = 0 ∨ t i = 1/2 ∨ t i = 1) ∧
      SubtourFeasible (squareTable v M H L t) ∧
      (∑ i, t i * w i) ≤ ∑ i, a i * w i := by
  classical
  let p := fun i => max (w i) 0
  obtain ⟨b,hb,hcut,hcost⟩ := hprice p (fun _ => le_max_right _ _)
  let A := univ.filter fun i => b i ≠ 0 ∨ w i < 0
  let d := squareEnds v pi
  have hin (i) (h : i ∉ A) : b i = 0 ∧ 0 ≤ w i := by
    simpa [A] using h
  have hcross (g : F → Bool) (hg : ∃ x y, g x ≠ g y) :
      1 ≤ ∑ i ∈ A, if g (d i).1 ≠ g (d i).2 then b i else 0 := by
    refine (hcut g hg).trans_eq (sum_subset (subset_univ A) ?_).symm
    intro i _ hi
    simp [(hin i hi).1]
  have hA : Connected d A := by
    intro g hg x y
    by_contra hxy
    have h := hcross g ⟨x,y,hxy⟩
    rw [sum_eq_zero (fun i hi => if_neg (not_not.mpr (hg i hi)))] at h
    norm_num at h
  have hbridge (i) (hi : i ∈ A) (h : ¬Connected d (A.erase i)) : 1 ≤ b i := by
    unfold Connected at h
    push_neg at h
    obtain ⟨g,hg,x,y,hxy⟩ := h
    have hc := hcross g ⟨x,y,hxy⟩
    rw [sum_eq_single_of_mem i hi (fun j hj hji =>
      if_neg (not_not.mpr (hg j (mem_erase.mpr ⟨hji,hj⟩))))] at hc
    split at hc
    · exact hc
    norm_num at hc
  let t : I → ℝ := fun i =>
    if i ∈ A then (if Connected d (A.erase i) then 1/2 else 1) else 0
  have hv' (i) : t i = 0 ∨ t i = 1/2 ∨ t i = 1 := by unfold t; split_ifs <;> simp
  refine ⟨t,hv',bridge_square_point hs hM hH hL hMi hHi he hc hv hw hn r A hA t
    (fun i hi => if_neg hi) ?_,?_⟩
  · intro i hi
    by_cases h : Connected d (A.erase i)
    · exact Or.inl ⟨h,by simp [t,hi,h]⟩
    exact Or.inr ⟨h,by simp [t,hi,h]⟩
  have hdiff : (∑ i, (t i * w i - a i * w i)) ≤ ∑ i, (b i * p i - a i * p i) := by
    apply sum_le_sum
    intro i _
    by_cases hnw : w i < 0
    · have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _, Or.inr hnw⟩
      have hle : a i ≤ t i := (hu i).trans (by
        simp only [t,if_pos hi]
        split <;> norm_num)
      simp only [p,max_eq_right hnw.le,mul_zero,sub_zero]
      exact sub_nonpos.mpr (mul_le_mul_of_nonpos_right hle hnw.le)
    have hle : t i ≤ b i := by
      by_cases hi : i ∈ A
      · simp only [t,if_pos hi]
        split
        · have hnz : b i ≠ 0 := ((mem_filter.mp hi).2).resolve_right hnw
          rcases (hb i).resolve_left hnz with h | h <;> norm_num [h]
        · exact hbridge i hi (by assumption)
      simp [t,hi,(hin i hi).1]
    rw [show p i = w i from max_eq_left (not_lt.mp hnw)]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hle (not_lt.mp hnw)) le_rfl
  rw [sum_sub_distrib,sum_sub_distrib] at hdiff
  linarith

#print axioms bridge_square_price

end FundamentalMatch
