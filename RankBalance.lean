import MixedFarkas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Lattice

/-!
# Optimum repair frequencies with linear restrictions on a distribution

Each edge has a frequency in each choice of rows. Minimize the largest
mean frequency under the local restrictions. The dual prices give
one obstruction with equality on each paid edge.
-/

namespace RailBridge.Paired
open Finset
open scoped Matrix
noncomputable section

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]

/-- A sum of nonnegative terms is zero only if each positive weight
multiplies a zero term. -/
private theorem mean_eq {p f : I → ℝ} {b : ℝ} (hp : p ∈ stdSimplex ℝ I)
    (hf : ∀ i, f i ≤ b) (hs : b ≤ ∑ i, p i * f i) (i : I) (hi : 0 < p i) : f i = b := by
  by_contra h
  have hlt := sum_lt_sum (s := univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hf j) (hp.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hf i) h) hi⟩
  rw [← sum_mul,hp.2,one_mul] at hlt
  exact not_lt.mpr hs hlt

private theorem mean_negative {a f : J → ℝ} (ha : ∀ j, 0 ≤ a j) (hf : ∀ j, f j ≤ 0)
    (hs : 0 ≤ ∑ j, a j * f j) (j : J) (hj : 0 < a j) : f j = 0 := by
  by_contra h
  have hlt := sum_lt_sum (s := univ)
    (fun k _ => mul_le_mul_of_nonneg_left (hf k) (ha k))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hf j) h) hj⟩
  simp only [mul_zero,sum_const_zero] at hlt
  exact not_lt.mpr hs hlt

/-- Interchange the two sums in a finite expectation. -/
theorem mean_exchange (p : I → ℝ) (w : E → ℝ) (r : I → E → ℝ) :
    (∑ i, p i * ∑ e, w e * r i e) = ∑ e, w e * ∑ i, p i * r i e := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Every positive price gives equality in the corresponding mean bound.
Each choice of positive mass minimizes the same linear cost. -/
theorem rank_balance [Nonempty E] (r : I → E → ℝ) (z : I → J → ℝ)
    (h : ∃ p ∈ stdSimplex ℝ I, ∀ j, (∑ i, p i * z i j) ≤ 0) :
    ∃ (ρ : ℝ) (p : I → ℝ) (w : E → ℝ) (a : J → ℝ),
      p ∈ stdSimplex ℝ I ∧ w ∈ stdSimplex ℝ E ∧ (∀ j, 0 ≤ a j) ∧
      (∀ j, (∑ i, p i * z i j) ≤ 0) ∧
      (∀ e, (∑ i, p i * r i e) ≤ ρ) ∧
      (∀ i, ρ ≤ (∑ e, w e * r i e) + ∑ j, a j * z i j) ∧
      (∀ j, 0 < a j → (∑ i, p i * z i j) = 0) ∧
      (∀ e, 0 < w e → (∑ i, p i * r i e) = ρ) ∧
      (∀ i, 0 < p i → (∑ e, w e * r i e) + ∑ j, a j * z i j = ρ) := by
  classical
  let S := stdSimplex ℝ I ∩ {p | ∀ j, (∑ i, p i * z i j) ≤ 0}
  have hc : IsCompact S := by
    refine (isCompact_stdSimplex I).inter_right ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).mul continuous_const) continuous_const
  let R (e : E) (p : I → ℝ) := ∑ i, p i * r i e
  let L (p : I → ℝ) := univ.sup' univ_nonempty (fun e => R e p)
  have hcont : Continuous L := Continuous.finset_sup'_apply (f := R) _ fun e _ =>
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨p,⟨hp,hz⟩,hmin⟩ := hc.exists_isMinOn (by
    obtain ⟨p,hp,hz⟩ := h
    exact ⟨p,hp,hz⟩) hcont.continuousOn
  let ρ := L p
  have hr (e) : (∑ i, p i * r i e) ≤ ρ := le_sup' (fun e => R e p) (mem_univ e)
  let g : I ⊕ J → I → ℝ
    | .inl k, i => if i = k then 1 else 0
    | .inr j, i => -z i j
  let f (e : E) (i : I) := ρ - r i e
  have halt (d : I → ℝ) (hd : ∀ k, 0 ≤ g k ⬝ᵥ d) : ∃ e, f e ⬝ᵥ d ≤ 0 := by
    have hd' (i : I) : 0 ≤ d i := by simpa [g,dotProduct] using hd (.inl i)
    by_cases h0 : ∀ i, d i = 0
    · exact ⟨Classical.arbitrary E,by simp [dotProduct,h0]⟩
    push_neg at h0
    obtain ⟨i,hi⟩ := h0
    have hd0 : 0 < ∑ i, d i := sum_pos' (fun i _ => hd' i)
      ⟨i,mem_univ _,lt_of_le_of_ne (hd' i) (Ne.symm hi)⟩
    let q (i) := d i / ∑ i, d i
    have hq : q ∈ S := by
      refine ⟨⟨fun i => div_nonneg (hd' i) hd0.le,?_⟩,fun j => ?_⟩
      · simp only [q,← sum_div,div_self hd0.ne']
      have hj := hd (.inr j)
      simp only [g,dotProduct,neg_mul,sum_neg_distrib,neg_nonneg] at hj
      simp only [q,div_mul_eq_mul_div,← sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (by simpa [mul_comm] using hj) hd0.le
    obtain ⟨e,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun e => R e q)
    have hle : ρ ≤ R e q := le_trans (hmin hq) he.le
    simp only [R,q,div_mul_eq_mul_div,← sum_div] at hle
    rw [le_div_iff₀ hd0] at hle
    refine ⟨e,?_⟩
    simp only [dotProduct,f,sub_mul,sum_sub_distrib,← mul_sum,sub_nonpos]
    exact hle.trans_eq (sum_congr rfl fun i _ => mul_comm _ _)
  obtain ⟨b,w,hb,hw,ht,he⟩ := MixedFarkas.mixed_alternative g f halt
  let a (j : J) := b (.inr j)
  have ha (j) : 0 ≤ a j := hb _
  let U (i) := (∑ e, w e * r i e) + ∑ j, a j * z i j
  have hU (i) : ρ ≤ U i := by
    have he' := he i
    rw [Fintype.sum_sum_type] at he'
    simp only [g,f,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,mul_ite,mul_one,mul_zero,
      sum_ite_eq,mem_univ,if_true,mul_neg,sum_neg_distrib] at he'
    unfold U a
    linarith only [he',hb (.inl i)]
  have hW : w ∈ stdSimplex ℝ E := ⟨hw,ht⟩
  have hU' : ρ ≤ ∑ i, p i * U i := by
    simpa only [← sum_mul,hp.2,one_mul] using
      sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hU i) (hp.1 i)
  have heq : (∑ i, p i * U i) = (∑ e, w e * ∑ i, p i * r i e) +
      ∑ j, a j * ∑ i, p i * z i j := by
    simp only [U,mul_add,sum_add_distrib]
    rw [mean_exchange p w r,mean_exchange p a z]
  have h₁ := sum_le_sum (s := univ) fun e _ => mul_le_mul_of_nonneg_left (hr e) (hw e)
  rw [← sum_mul,ht,one_mul] at h₁
  have h₂ := sum_nonpos (s := univ) fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha j) (hz j)
  rw [heq] at hU'
  refine ⟨ρ,p,w,a,hp,hW,ha,hz,hr,hU,mean_negative ha hz (by linarith only [h₁,hU']),
    mean_eq hW hr (by linarith only [h₂,hU']),?_⟩
  intro i hi
  have h₃ : -ρ ≤ ∑ k, p k * -U k := by
    rw [show (∑ k, p k * -U k) = -(∑ k, p k * U k) by simp,heq]
    linarith only [h₁,h₂]
  exact neg_injective (mean_eq hp (fun j => neg_le_neg (hU j)) h₃ i hi)

#print axioms rank_balance

/-- The constraints on the choices are feasible if each nonnegative
linear combination has a nonpositive choice. At a failed bound, the
optimal prices and the distribution have a strictly larger value. -/
theorem forced_balance [Nonempty E] (r : I → E → ℝ) (z : I → J → ℝ)
    (hzero : ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∃ i, (∑ j, a j * z i j) ≤ 0)
    {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) {b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    {c : ℝ} (hbad : ∀ i, c * (∑ e, u e) < (∑ e, u e * r i e) + ∑ j, b j * z i j) :
    ∃ (ρ : ℝ) (p : I → ℝ) (w : E → ℝ) (a : J → ℝ),
      c < ρ ∧ p ∈ stdSimplex ℝ I ∧ w ∈ stdSimplex ℝ E ∧ (∀ j, 0 ≤ a j) ∧
      (∀ j, (∑ i, p i * z i j) ≤ 0) ∧
      (∀ e, (∑ i, p i * r i e) ≤ ρ) ∧
      (∀ i, ρ ≤ (∑ e, w e * r i e) + ∑ j, a j * z i j) ∧
      (∀ j, 0 < a j → (∑ i, p i * z i j) = 0) ∧
      (∀ e, 0 < w e → (∑ i, p i * r i e) = ρ) ∧
      (∀ i, 0 < p i → (∑ e, w e * r i e) + ∑ j, a j * z i j = ρ) := by
  classical
  let g (j k : J) : ℝ := if k = j then 1 else 0
  have hfeas : ∃ p ∈ stdSimplex ℝ I, ∀ j, (∑ i, p i * z i j) ≤ 0 := by
    obtain ⟨a,p,ha,hp,ht,he⟩ := MixedFarkas.mixed_alternative g z (by
      intro d hd
      obtain ⟨i,hi⟩ := hzero d (fun k => by simpa [g,dotProduct] using hd k)
      exact ⟨i,by simpa [dotProduct,mul_comm] using hi⟩)
    refine ⟨p,⟨hp,ht⟩,fun j => ?_⟩
    have := he j
    simp [g] at this
    linarith only [this,ha j]
  obtain ⟨ρ,p,w,a,hp,hw,ha,hz,hr,hh⟩ := rank_balance r z hfeas
  refine ⟨ρ,p,w,a,?_,hp,hw,ha,hz,hr,hh⟩
  by_contra! h
  have hlt := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hbad i).le (hp.1 i)) (by
      obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 from hp.2 ▸ one_ne_zero)
      exact ⟨i,hi,mul_lt_mul_of_pos_left (hbad i) (lt_of_le_of_ne (hp.1 i) hi'.symm)⟩)
  rw [← sum_mul,hp.2,one_mul] at hlt
  simp only [mul_add,sum_add_distrib] at hlt
  rw [mean_exchange p u r,mean_exchange p b z] at hlt
  have h₁ := sum_le_sum (s := univ) fun e _ => mul_le_mul_of_nonneg_left ((hr e).trans h) (hu e)
  have h₂ := sum_nonpos (s := univ) fun j _ => mul_nonpos_of_nonneg_of_nonpos (hb j) (hz j)
  rw [← sum_mul] at h₁
  linarith only [h₁,h₂,hlt]

#print axioms forced_balance

end
end RailBridge.Paired
