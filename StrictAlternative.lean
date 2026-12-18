import MixedFarkas

/-!
# Strict complementarity for a finite set of rows

One nonnegative dependence and one cost divide the rows into two sets.
A row has positive weight if and only if its slack is zero for all feasible costs.
-/

namespace MixedFarkas
open Finset
open scoped Matrix
noncomputable section

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

/-- One feasible cost has a positive slack on each row that can have positive slack. -/
private theorem maximum_slacks (A : I → E → ℝ) :
    ∃ d : E → ℝ, (∀ i, 0 ≤ A i ⬝ᵥ d) ∧
    ∀ i, A i ⬝ᵥ d = 0 → ∀ z : E → ℝ, (∀ j, 0 ≤ A j ⬝ᵥ z) → A i ⬝ᵥ z ≤ 0 := by
  classical
  have hex (i : I) : ∃ d : E → ℝ, (∀ j, 0 ≤ A j ⬝ᵥ d) ∧
      (A i ⬝ᵥ d = 0 → ∀ z : E → ℝ, (∀ j, 0 ≤ A j ⬝ᵥ z) → A i ⬝ᵥ z ≤ 0) := by
    by_cases h : ∃ z : E → ℝ, (∀ j, 0 ≤ A j ⬝ᵥ z) ∧ 0 < A i ⬝ᵥ z
    · obtain ⟨z, hz, hi⟩ := h
      exact ⟨z, hz, fun he => (hi.ne' he).elim⟩
    exact ⟨0, by simp, fun _ z hz => not_lt.mp fun hp => h ⟨z, hz, hp⟩⟩
  choose d hd hdmax using hex
  have hdot (j : I) : A j ⬝ᵥ (∑ i, d i) = ∑ i, A j ⬝ᵥ d i := by
    simp only [dotProduct, sum_apply, mul_sum]
    exact sum_comm
  refine ⟨∑ i, d i, fun j => ?_, ?_⟩
  · rw [hdot]
    exact sum_nonneg fun i _ => hd i j
  intro i h
  rw [hdot] at h
  exact hdmax i ((sum_eq_zero_iff_of_nonneg (fun j _ => hd j i)).mp h i (mem_univ i))

/-- Each row has positive weight or positive slack. -/
theorem strict_dependence (A : I → E → ℝ) :
    ∃ (w : I → ℝ) (d : E → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ e, ∑ i, w i * A i e = 0) ∧
      (∀ i, 0 ≤ A i ⬝ᵥ d) ∧ (∀ i, 0 < w i ↔ A i ⬝ᵥ d = 0) := by
  classical
  obtain ⟨d, hd, hdm⟩ := maximum_slacks A
  have hdep (i : I) : ∃ u : I → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ e, ∑ j, u j * A j e = 0) ∧
      (A i ⬝ᵥ d = 0 → 0 < u i) := by
    by_cases he : A i ⬝ᵥ d = 0
    · obtain ⟨a, p, ha, _, hp, heq⟩ := mixed_alternative A (fun _ : Unit => A i)
        (fun z hz => ⟨(), hdm i he z hz⟩)
      simp only [Fintype.sum_unique] at hp heq
      refine ⟨fun j => (if j = i then 1 else 0) + a j, ?_, ?_, ?_⟩
      · intro j
        exact add_nonneg (by split <;> norm_num) (ha j)
      · intro e
        simpa [hp, add_mul, sum_add_distrib, ite_mul] using heq e
      · intro _
        simpa using add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 by norm_num) (ha i)
    exact ⟨0, by simp, by simp, fun h => (he h).elim⟩
  choose u hu huA huPos using hdep
  let w := fun i => ∑ j, u j i
  have hw (i : I) : 0 ≤ w i := sum_nonneg fun j _ => hu j i
  have hwA (e) : ∑ i, w i * A i e = 0 := by
    simp only [w, sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => huA j e
  refine ⟨w, d, hw, hwA, hd, ?_⟩
  intro i
  constructor
  · intro hi
    have htot : ∑ j, w j * (A j ⬝ᵥ d) = 0 := by
      simp only [dotProduct, mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul, hwA, zero_mul, sum_const_zero]
    have h := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j) (hd j)).mp htot
    exact (mul_eq_zero.mp (h i (mem_univ _))).resolve_left hi.ne'
  · intro he
    exact (huPos i he).trans_le (single_le_sum (f := fun j => u j i)
      (fun j _ => hu j i) (mem_univ i))

/-- Each coefficient is positive if and only if its row is tight at the specified cost. -/
theorem strict_mixed (g : I → E → ℝ) (h : J → E → ℝ)
    (halt : ∀ d : E → ℝ, (∀ i, 0 ≤ g i ⬝ᵥ d) → ∃ j, h j ⬝ᵥ d ≤ 0) :
    ∃ (a : I → ℝ) (p : J → ℝ) (d : E → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ p j) ∧
      ∑ j, p j = 1 ∧
      (∀ e, (∑ j, p j * h j e) + ∑ i, a i * g i e = 0) ∧
      (∀ i, 0 ≤ g i ⬝ᵥ d) ∧ (∀ j, 0 ≤ h j ⬝ᵥ d) ∧
      (∀ i, 0 < a i ↔ g i ⬝ᵥ d = 0) ∧ (∀ j, 0 < p j ↔ h j ⬝ᵥ d = 0) := by
  classical
  obtain ⟨w, d, hw, he, hd, hh⟩ := strict_dependence (Sum.elim h g)
  let W := ∑ j : J, w (.inl j)
  obtain ⟨j, hj⟩ := halt d (fun i => hd (.inr i))
  have hjp : 0 < w (.inl j) := (hh _).mpr (le_antisymm hj (hd _))
  have hW : 0 < W := hjp.trans_le (single_le_sum (f := fun j => w (.inl j))
    (fun j _ => hw _) (mem_univ j))
  refine ⟨fun i => w (.inr i) / W, fun j => w (.inl j) / W, d,
    fun i => div_nonneg (hw _) hW.le, fun j => div_nonneg (hw _) hW.le, ?_, ?_,
    fun i => hd (.inr i), fun j => hd (.inl j), ?_, ?_⟩
  · rw [← sum_div]
    exact div_self hW.ne'
  · intro e
    have he' := he e
    rw [Fintype.sum_sum_type] at he'
    simp only [Sum.elim_inl, Sum.elim_inr] at he'
    simp only [div_mul_eq_mul_div, ← sum_div, ← add_div, he', zero_div]
  · intro i
    rw [div_pos_iff_of_pos_right hW]
    exact hh (.inr i)
  intro j
  rw [div_pos_iff_of_pos_right hW]
  exact hh (.inl j)

/-- At the minimum feasible factor the price of the input is positive.
Add one row for the input. A positive coefficient on that row would lower the factor. -/
theorem strict_endpoint (g : I → E → ℝ) (h : J → E → ℝ) (x : E → ℝ)
    (halt : ∀ d : E → ℝ, (∀ i, 0 ≤ g i ⬝ᵥ d) → ∃ j, h j ⬝ᵥ d ≤ 0) :
    ∃ (a : I → ℝ) (p : J → ℝ) (d : E → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ p j) ∧
      ∑ j, p j = 1 ∧
      (∀ e, (∑ j, p j * h j e) + ∑ i, a i * g i e = 0) ∧
      (∀ i, 0 ≤ g i ⬝ᵥ d) ∧ (∀ j, 0 ≤ h j ⬝ᵥ d) ∧
      (∀ i, 0 < a i ↔ g i ⬝ᵥ d = 0) ∧
      ((∀ t : ℝ, 0 < t → ∃ z : E → ℝ,
        (∀ i, 0 ≤ g i ⬝ᵥ z) ∧ ∀ j, 0 < h j ⬝ᵥ z + t * (x ⬝ᵥ z)) → 0 < x ⬝ᵥ d) := by
  classical
  by_cases hmin : ∀ t : ℝ, 0 < t → ∃ z : E → ℝ,
        (∀ i, 0 ≤ g i ⬝ᵥ z) ∧ ∀ j, 0 < h j ⬝ᵥ z + t * (x ⬝ᵥ z)
  swap
  · obtain ⟨a,p,d,ha,hp,hs,he,hd,hd',hi,_⟩ := strict_mixed g h halt
    exact ⟨a,p,d,ha,hp,hs,he,hd,hd',hi,fun h => (hmin h).elim⟩
  let G := Sum.elim g (fun _ : Unit => x)
  obtain ⟨a,p,d,ha,hp,hs,he,hd,hd',hi,_⟩ :=
    strict_mixed G h (fun z hz => halt z fun i => hz (.inl i))
  let t := a (.inr ())
  have he' (e : E) :
      (∑ j, p j * h j e) + (∑ i, a (.inl i) * g i e) + t * x e = 0 := by
    simpa only [G, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, ← add_assoc, t] using he e
  have ht : t = 0 := by
    refine le_antisymm (not_lt.mp ?_) (ha _)
    intro ht
    obtain ⟨z, hz, hz'⟩ := hmin t ht
    have hu : (∑ j, p j * (h j ⬝ᵥ z + t * (x ⬝ᵥ z))) +
        (∑ i, a (.inl i) * (g i ⬝ᵥ z)) = 0 := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]
      simp only [dotProduct, mul_sum, ← mul_assoc]
      rw [sum_comm, sum_comm (s := univ) (f := fun i e => a (.inl i) * g i e * z e)]
      simp only [← sum_mul, ← sum_add_distrib, ← add_mul]
      apply sum_eq_zero
      intro e _
      rw [add_right_comm, he', zero_mul]
    obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
      by_contra! hp0
      have hle := sum_nonpos (s := univ) (fun j _ => hp0 j)
      linarith only [hs, hle]
    exact (add_pos_of_pos_of_nonneg (sum_pos' (fun k _ => mul_nonneg (hp k) (hz' k).le)
      ⟨j, mem_univ j, mul_pos hj (hz' j)⟩)
      (sum_nonneg fun i _ => mul_nonneg (ha _) (hz i))).ne' hu
  refine ⟨fun i => a (.inl i), p, d, fun i => ha _, hp, hs, ?_,
    fun i => hd (.inl i), hd', fun i => hi (.inl i), fun _ => ?_⟩
  · exact fun e => by simpa only [ht, zero_mul, add_zero] using he' e
  exact lt_of_le_of_ne (hd (.inr ())) fun h =>
    ((hi (.inr ())).mpr h.symm).ne' ht

#print axioms strict_endpoint
#print axioms strict_mixed
#print axioms strict_dependence
end
end MixedFarkas
