import Mathlib.Tactic

/-!
# A reserve for tight cuts

Add a fraction of the event that all four edges occur. This raises the
mean, but it can decrease the sum of the positive covariances by more.
-/

namespace CutLaw

noncomputable section

/-- Coefficient of a squared coordinate after the extra payment. -/
def coeff (s b c : ℝ) : ℝ := b*c - s*(1+b)*(1+c)/4

private theorem one_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0)
    (hs : a + b + c = -1) :
    (1 - a^2) * max (b*c) 0 + (1 - b^2) * max (a*c) 0 + (1 - c^2) * max (a*b) 0 ≤
      11/40 + a*b*c := by
  have hbc := mul_nonneg_of_nonpos_of_nonpos hb hc
  rw [max_eq_left hbc, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hc),
    max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hb)]
  by_cases h : 1 - a - a^2 ≤ 0
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hbc]
  have ht : 4 * (b*c) ≤ (1+a)^2 := by
    rw [show 1+a = -(b+c) by linarith only [hs]]
    nlinarith only [sq_nonneg (b-c)]
  nlinarith only [mul_le_mul_of_nonneg_left ht (le_of_not_ge h),
    sq_nonneg (16*a-3), mul_nonneg (sq_nonneg (6*a-1)) (show 0 ≤ 3*a+1 by linarith),
    pow_nonneg ha 4]

private theorem three_nonpos {t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (htu : u ≤ t) (htv : v ≤ t) (hs : t + u + v = 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (0 ≤ coeff s (-u) (-v) ∧ 0 ≤ coeff s (-t) (-v) ∧ 0 ≤ coeff s (-t) (-u)) ∧
      (1-t^2) * coeff s (-u) (-v) + (1-u^2) * coeff s (-t) (-v) +
        (1-v^2) * coeff s (-t) (-u) ≤ 1/4 - t*u*v - s*(1-t)*(1-u)*(1-v)/4 := by
  have hu' : 0 < 1-u := by linarith
  have hv' : 0 < 1-v := by linarith
  let s := 4*u*v/((1-u)*(1-v))
  have hden := mul_pos hu' hv'
  have hid : s*(1-u)*(1-v) = 4*u*v := by
    unfold s
    rw [mul_assoc,div_mul_cancel₀ _ hden.ne']
  refine ⟨s, div_nonneg (by positivity) hden.le, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_le_mul (show 2*u ≤ 1-v by linarith)
      (show 2*v ≤ 1-u by linarith) (by positivity) hv'.le]
  · unfold coeff
    refine ⟨by linarith only [hid],?_,?_⟩
    · apply nonneg_of_mul_nonneg_left _ hu'
      nlinarith only [congrArg (fun x : ℝ => x*(1-t)) hid,mul_le_mul_of_nonneg_right htu hv]
    · apply nonneg_of_mul_nonneg_left _ hv'
      nlinarith only [congrArg (fun x : ℝ => x*(1-t)) hid,mul_le_mul_of_nonneg_right htv hu]
  have hval : t*(1-t) + (3*t-2)*u*v ≤ 1/4 := by
    rcases le_total t (2/3) with ht|ht
    · nlinarith only [sq_nonneg (2*t-1),
        mul_nonpos_of_nonpos_of_nonneg (show 3*t-2 ≤ 0 by linarith) (mul_nonneg hu hv)]
    have hp : u*v ≤ 1/36 := by
      nlinarith only [sq_nonneg (u-v),
        mul_self_le_mul_self (add_nonneg hu hv) (show u+v ≤ 1/3 by linarith)]
    nlinarith only [hp, mul_le_mul_of_nonneg_right (show 3*t-2 ≤ 1 by linarith) (mul_nonneg hu hv),
      sq_le_sq₀ (show (0:ℝ) ≤ 1/6 by norm_num) (show 0 ≤ t-1/2 by linarith) |>.mpr
        (show 1/6 ≤ t-1/2 by linarith)]
  unfold coeff
  nlinarith only [hval, congrArg (fun z : ℝ => z*t) hs,
    congrArg (fun z : ℝ => z*t*u*v) hs, congrArg (fun z : ℝ => z*(1-t)) hid,
    congrArg (fun z : ℝ => z*s*(1-t)*(1-u)*(1-v)) hs]


private theorem comm (s b c : ℝ) : coeff s b c = coeff s c b := by unfold coeff; ring

/-- The reserve is zero if an extra eigenvalue is positive. Otherwise
the coefficient at the smallest eigenvalue can be made zero. -/
theorem pick_bonus {a b c : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (hs : a+b+c = -1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (s = 0 ∨ (0 ≤ coeff s b c ∧ 0 ≤ coeff s a c ∧ 0 ≤ coeff s a b)) ∧
      (1-a^2) * max (coeff s b c) 0 + (1-b^2) * max (coeff s a c) 0 +
        (1-c^2) * max (coeff s a b) 0 ≤ 11/40 + a*b*c - s*(1+a)*(1+b)*(1+c)/4 := by
  by_cases h : 0 ≤ a ∨ 0 ≤ b ∨ 0 ≤ c
  · refine ⟨0,le_rfl,zero_le_one,Or.inl rfl,?_⟩
    simp only [coeff,zero_mul,zero_div,sub_zero]
    rcases h with h|h|h
    · exact one_pos h (by linarith) (by linarith) hs
    · have hi := one_pos h (show a ≤ 0 by linarith) (show c ≤ 0 by linarith) (by linarith)
      rw [mul_comm b a] at hi
      linarith only [hi]
    have hi := one_pos h (show a ≤ 0 by linarith) (show b ≤ 0 by linarith) (by linarith)
    rw [mul_comm c a,mul_comm c b] at hi
    linarith only [hi]
  push_neg at h
  have hn {x y z : ℝ} (hy : y < 0) (hz : z < 0) (hxy : x ≤ y) (hxz : x ≤ z)
      (hsum : x+y+z = -1) :
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        (0 ≤ coeff s y z ∧ 0 ≤ coeff s x z ∧ 0 ≤ coeff s x y) ∧
        (1-x^2) * max (coeff s y z) 0 + (1-y^2) * max (coeff s x z) 0 +
          (1-z^2) * max (coeff s x y) 0 ≤ 1/4 + x*y*z - s*(1+x)*(1+y)*(1+z)/4 := by
    obtain ⟨s,hs₀,hs₁,hn,he⟩ := three_nonpos (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hz.le)
      (neg_le_neg hxy) (neg_le_neg hxz) (by linarith)
    simp only [neg_neg,neg_sq] at hn he
    refine ⟨s,hs₀,hs₁,hn,?_⟩
    rw [max_eq_left hn.1,max_eq_left hn.2.1,max_eq_left hn.2.2]
    linarith only [he]
  rcases le_total a b with hab|hab
  · rcases le_total a c with hac|hac
    · obtain ⟨s,hs₀,hs₁,hn,he⟩ := hn h.2.1 h.2.2 hab hac hs
      exact ⟨s,hs₀,hs₁,Or.inr hn,by linarith only [he]⟩
    obtain ⟨s,hs₀,hs₁,hh,he⟩ := hn h.1 h.2.1 hac (hac.trans hab) (by linarith)
    rw [comm s c a,comm s c b] at hh he
    exact ⟨s,hs₀,hs₁,Or.inr ⟨hh.2.1,hh.2.2,hh.1⟩,by linarith only [he]⟩
  rcases le_total b c with hbc|hbc
  · obtain ⟨s,hs₀,hs₁,hh,he⟩ := hn h.1 h.2.2 hab hbc (by linarith)
    rw [comm s b a] at hh he
    exact ⟨s,hs₀,hs₁,Or.inr ⟨hh.2.1,hh.1,hh.2.2⟩,by linarith only [he]⟩
  obtain ⟨s,hs₀,hs₁,hh,he⟩ := hn h.1 h.2.1 (hbc.trans hab) hbc (by linarith)
  rw [comm s c a,comm s c b] at hh he
  exact ⟨s,hs₀,hs₁,Or.inr ⟨hh.2.1,hh.2.2,hh.1⟩,by linarith only [he]⟩

#print axioms pick_bonus

end
end CutLaw
