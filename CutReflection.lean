import CutBlock
import AffinePrices
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Odd cut prices for a projection law

Use the sign of an edge, positive for inclusion and negative for absence.
A principal determinant gives the mean product of the signs. Add a diagonal
term to force the inclusion of an exterior edge.
-/

namespace CutLaw

open Matrix Finset

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {p : I → ℝ} {H : I → Finset E} {C : Finset E} {R : Matrix E E ℝ}

/-- The diagonal perturbation identity for the reflection R = 2P − 1. -/
def Reflection (p : I → ℝ) (H : I → Finset E) (R : Matrix E E ℝ) : Prop :=
  R.IsSymm ∧ R * R = 1 ∧ (∀ e, R e e = 0) ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → E), Function.Injective f →
    ∀ t : J → ℝ, (R.submatrix f f + diagonal t).det =
      ∑ i, p i * ∏ j, ((if f j ∈ H i then 1 else -1) + t j)

/-- Restrict the law to odd crossings. -/
def oddRows (p : I → ℝ) (H : I → Finset E) (C : Finset E) (i : I) : ℝ :=
  if Odd (crossings H C i) then p i else 0

omit [Fintype E] [Fintype I] in
private theorem signs_four {f : Fin 4 → E} (hf : Function.Injective f)
    (him : univ.image f = C) (i : I) :
    p i * (∏ j, (if f j ∈ H i then (1:ℝ) else -1)) = p i - 2 * oddRows p H C i := by
  have he (e : E) : (if e ∈ H i then (1:ℝ) else -1) = - (if e ∈ H i then -1 else 1) := by
    split <;> norm_num
  have hh : (∏ j, (if f j ∈ H i then (1:ℝ) else -1)) =
      (-1:ℝ) ^ crossings H C i := by
    simp_rw [he,prod_neg]
    rw [card_univ,Fintype.card_fin,show (-1:ℝ)^4 = 1 by norm_num,one_mul,
      ← prod_image (f := fun e => if e ∈ H i then (-1:ℝ) else 1) hf.injOn,him,
      ← prod_filter,filter_mem_eq_inter,prod_const]
    rfl
  rw [hh]
  rcases Nat.even_or_odd (crossings H C i) with h|h
  · simp [h.neg_one_pow,oddRows,Nat.not_odd_iff_even.mpr h]
  rw [h.neg_one_pow,oddRows,if_pos h]
  ring

private theorem four_edges (h : Reflection p H R) (h1 : ∑ i, p i = 1)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C) :
    (R.submatrix f f).det = 1 - 2 * ∑ i, oddRows p H C i := by
  have hdet := h.2.2.2 _ f hf (fun _ => 0)
  simpa only [diagonal_zero,add_zero,signs_four hf him,sum_sub_distrib,← mul_sum,h1] using hdet

private theorem full_cut (h : Reflection p H R) (hc : ∀ i, (C ∩ H i).Nonempty)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C) :
    (1 - R.submatrix f f).det = 0 := by
  have hd := h.2.2.2 _ f hf (fun _ => -1)
  have ht : diagonal (fun _ : Fin 4 => (-1:ℝ)) = -1 := by
    rw [← diagonal_one,diagonal_neg]
  rw [ht, ← sub_eq_add_neg, ← neg_sub, det_neg,Fintype.card_fin,
    show (-1:ℝ)^4 = 1 by norm_num,one_mul] at hd
  rw [hd]
  apply sum_eq_zero
  intro i _
  obtain ⟨e,he⟩ := hc i
  obtain ⟨he,hi⟩ := mem_inter.mp he
  rw [← him] at he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  exact mul_eq_zero_of_right _ (prod_eq_zero hj (by rw [if_pos hi]; norm_num))

omit [Fintype E] in
private theorem enumerate {n : ℕ} (hc : C.card = n) :
    ∃ f : Fin n → E, Function.Injective f ∧ univ.image f = C := by
  let a : Fin n ≃ C := (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hc)).symm
  refine ⟨fun j => (a j).val, Subtype.val_injective.comp a.injective, ?_⟩
  ext e
  exact ⟨fun he => by obtain ⟨j,_,rfl⟩ := mem_image.mp he; exact (a j).property,
    fun he => mem_image.mpr ⟨a.symm ⟨e,he⟩,mem_univ _,by simp⟩⟩

private theorem inside_sign (h : Reflection p H R) (h1 : ∑ i, p i = 1)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C)
    (hC : C.card = 4) (hn : ∀ e ∈ C, ∀ g ∈ C, 0 ≤ R e g)
    (e : E) (he : e ∈ C) (hx : mass p H e = 1/2) :
    covariance p (oddRows p H C) H e ≤ 0 := by
  obtain ⟨g,hg,hgC⟩ := enumerate (show (C.erase e).card = 3 by rw [card_erase_of_mem he,hC])
  have hg' (j : Fin 3) : g j ∈ C :=
    mem_of_mem_erase (hgC ▸ mem_image_of_mem g (mem_univ j) : g j ∈ C.erase e)
  have hnonneg : 0 ≤ (R.submatrix g g).det := by
    have hm (j k : Fin 3) := hn _ (hg' j) _ (hg' k)
    simp only [det_fin_three, submatrix_apply,h.2.2.1,zero_mul,mul_zero,
      sub_zero,zero_add]
    exact add_nonneg (mul_nonneg (mul_nonneg (hm _ _) (hm _ _)) (hm _ _))
      (mul_nonneg (mul_nonneg (hm _ _) (hm _ _)) (hm _ _))
  have hdet := h.2.2.2 _ g hg (fun _ => 0)
  simp only [diagonal_zero,add_zero] at hdet
  have hrow (i : I) :
      p i * (∏ j, if g j ∈ H i then (1:ℝ) else -1) =
      2 * (if e ∈ H i then p i else 0) - p i -
        4 * (if e ∈ H i then oddRows p H C i else 0) + 2 * oddRows p H C i := by
    have hs := signs_four (p := p) (H := H) hf him i
    let s (d : E) : ℝ := if d ∈ H i then 1 else -1
    change p i * (∏ j, s (g j)) = _
    change p i * (∏ j, s (f j)) = _ at hs
    rw [← prod_image hf.injOn,him,← mul_prod_erase C s he] at hs
    rw [← prod_image hg.injOn,hgC]
    by_cases hi : e ∈ H i <;> simp only [s,hi,if_true,if_false,not_true_eq_false] at hs ⊢ <;>
      linarith only [hs]
  simp_rw [hrow,sum_add_distrib,sum_sub_distrib,← mul_sum] at hdet
  unfold covariance mass
  unfold mass at hx
  rw [hx]
  linarith only [hdet,hnonneg,h1,hx]

/-- Restrict the law to rows that contain all the cut edges. -/
def allRows (p : I → ℝ) (H : I → Finset E) (C : Finset E) (i : I) : ℝ :=
  if C ⊆ H i then p i else 0

omit [Fintype I] [Fintype E] in
private theorem inclusion_prod {f : Fin 4 → E} (him : univ.image f = C) (i : I) :
    p i * (∏ j, ((if f j ∈ H i then (1:ℝ) else -1) + 1)) = 16 * allRows p H C i := by
  by_cases hi : C ⊆ H i
  · have hh (j : Fin 4) : f j ∈ H i := hi (him ▸ mem_image_of_mem _ (mem_univ _))
    norm_num [hh,allRows,hi]
    ring
  obtain ⟨e,he,hne⟩ := not_subset.mp hi
  rw [← him] at he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  rw [prod_eq_zero hj (by rw [if_neg hne]; norm_num)]
  simp [allRows,hi]

private theorem inclusion_det (h : Reflection p H R)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C) :
    (R.submatrix f f + 1).det = 16 * ∑ i, allRows p H C i := by
  simpa only [diagonal_one,inclusion_prod him,← mul_sum] using h.2.2.2 _ f hf (fun _ => 1)

private theorem inside_drop (h : Reflection p H R) (h1 : ∑ i, p i = 1)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C)
    (j : Fin 4) (hx : mass p H (f j) = 1/2) :
    let b := (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ j
    4 * covariance p (oddRows p H C) H (f j) =
      (R.submatrix f f - vecMulVec b b).det - (R.submatrix f f).det := by
  intro b
  let t (k : Fin 4) : ℝ := if k = j then -1 else 0
  have ht : diagonal t = -vecMulVec b b := by
    ext i k
    simp only [b,vecMulVec_apply,diagonal_apply,Matrix.one_apply,t,transpose_apply,neg_apply]
    split_ifs <;> first | ring1 | subst_vars; contradiction
  have hb (i : I) :
      p i * (∏ k, ((if f k ∈ H i then (1:ℝ) else -1) + t k)) =
      2*p i - 4 * oddRows p H C i - 2 * (if f j ∈ H i then p i else 0) +
        4 * (if f j ∈ H i then oddRows p H C i else 0) := by
    let v (k) : ℝ := if f k ∈ H i then 1 else -1
    have hp : (∏ k, (v k + t k)) = (1-v j) * ∏ k, v k := by
      rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ v (mem_univ j)]
      have he : (∏ k ∈ univ.erase j, (v k + t k)) = ∏ k ∈ univ.erase j, v k :=
        prod_congr rfl fun k hk => by simp [t,(mem_erase.mp hk).1]
      rw [he]
      by_cases hi : f j ∈ H i <;> simp [v,t,hi]
      ring
    change p i * (∏ k, (v k + t k)) = _
    rw [hp,mul_left_comm,show p i * (∏ k, v k) = _ from signs_four hf him i]
    by_cases hi : f j ∈ H i <;> simp [v,hi]
    ring
  have hdet := h.2.2.2 _ f hf t
  simp_rw [ht,← sub_eq_add_neg,hb,sum_add_distrib,sum_sub_distrib,← mul_sum] at hdet
  rw [four_edges h h1 hf him,hdet]
  unfold covariance mass
  unfold mass at hx
  rw [hx,h1]
  ring

private theorem exterior_det (h : Reflection p H R)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C)
    (e : E) (he : e ∉ C) (z : Fin 4 → ℝ) :
    let b (j : Fin 4) := R (f j) e
    (R.submatrix f f + diagonal z - vecMulVec b b).det =
      ∑ i, if e ∈ H i then 2 * (p i * ∏ j, ((if f j ∈ H i then 1 else -1) + z j)) else 0 := by
  intro b
  let g : Fin 4 ⊕ Unit → E := Sum.elim f (fun _ => e)
  let t : Fin 4 ⊕ Unit → ℝ := Sum.elim z (fun _ => 1)
  have hf' (j) : f j ≠ e := by
    rintro rfl
    exact he (him ▸ mem_image_of_mem _ (mem_univ _))
  have hg : Function.Injective g := by
    rintro (j|u) (k|v) h'
    · exact congrArg Sum.inl (hf h')
    · exact (hf' j h').elim
    · exact (hf' k h'.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hM : R.submatrix g g + diagonal t =
      fromBlocks (R.submatrix f f + diagonal z) (replicateCol Unit b) (replicateRow Unit b) 1 := by
    ext (j|u) (k|v)
    · simp [diagonal_apply,g,t]
    · simp [diagonal_apply,g,t,b,replicateCol]
    · simp [diagonal_apply,g,t,b,replicateRow,h.1.apply e (f k)]
    · cases u; cases v; simp [diagonal_apply,g,t,h.2.2.1]
  have hdet := h.2.2.2 _ g hg t
  rw [hM] at hdet
  have hschur := det_fromBlocks_one₂₂ (R.submatrix f f + diagonal z)
    (replicateCol Unit b) (replicateRow Unit b)
  rw [← vecMulVec_eq Unit b b] at hschur
  have heq : (R.submatrix f f + diagonal z - vecMulVec b b).det =
      ∑ i, p i * ∏ j, ((if g j ∈ H i then 1 else -1) + t j) := by
    refine hschur.symm.trans (Eq.trans ?_ hdet)
    congr 1
  rw [heq]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum_type]
  by_cases hi : e ∈ H i <;> simp [g,t,Fintype.prod_unique,hi]
  ring

private theorem complement_block (h : Reflection p H R)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C)
    {B : Matrix (Fin 4) E ℝ} (hB : ∀ j e, B j e = if e ∈ C then 0 else R (f j) e) :
    B * Bᵀ = 1 - R.submatrix f f * R.submatrix f f := by
  ext j k
  let g (e : E) := R (f j) e * R e (f k)
  have he : (B * Bᵀ) j k = ∑ e ∈ Cᶜ, g e := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply,hB]
    calc
      _ = ∑ e, if e ∈ Cᶜ then g e else 0 := by
        refine sum_congr rfl fun e _ => ?_
        by_cases h' : e ∈ C <;> simp [h',g,h.1.apply e (f k)]
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have hc : (R.submatrix f f * R.submatrix f f) j k = ∑ e ∈ C, g e := by
    rw [← him,sum_image hf.injOn]
    rfl
  have hh : ∑ e, g e = (1 : Matrix (Fin 4) (Fin 4) ℝ) j k := by
    change (R * R) (f j) (f k) = _
    simp [h.2.1,Matrix.one_apply,hf.eq_iff]
  rw [Matrix.sub_apply,hc,he,← hh,← sum_add_sum_compl C]
  ring

private theorem exterior_cov (h : Reflection p H R) (h1 : ∑ i, p i = 1)
    {f : Fin 4 → E} (hf : Function.Injective f) (him : univ.image f = C)
    (e : E) (he : e ∉ C) (hx : mass p H e = 1/2) :
    let b (j : Fin 4) := R (f j) e
    let A := R.submatrix f f
    4 * covariance p (oddRows p H C) H e = A.det - (A - vecMulVec b b).det ∧
    32 * covariance p (allRows p H C) H e = (A + 1 - vecMulVec b b).det - (A + 1).det := by
  intro b A
  have h₀ := exterior_det h hf him e he (fun _ => 0)
  have h₁ := exterior_det h hf him e he (fun _ => 1)
  simp only [diagonal_zero, add_zero, signs_four hf him] at h₀
  simp only [diagonal_one, inclusion_prod him] at h₁
  have hmass : (A - vecMulVec b b).det =
      2 * mass p H e - 4 * mass (oddRows p H C) H e := by
    unfold A b mass
    rw [h₀, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  have hfull : (A + 1 - vecMulVec b b).det = 32 * mass (allRows p H C) H e := by
    unfold A b mass
    rw [h₁, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  unfold covariance
  rw [hmass,hfull,hx]
  unfold A
  rw [four_edges h h1 hf him,inclusion_det h hf him]
  constructor <;> ring

omit [Fintype E] in
private theorem interior_cov (hx : ∀ e, mass p H e = 1/2) (e : E) (he : e ∈ C) :
    covariance p (allRows p H C) H e = (∑ i, allRows p H C i)/2 := by
  have hm : mass (allRows p H C) H e = ∑ i, allRows p H C i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : C ⊆ H i
    · rw [if_pos (hi he)]
    simp [allRows,hi]
  rw [covariance,hm,hx]
  ring

/-- One reserve coefficient suffices for all affine prices of this cut.
The coefficient multiplies the event that every cut edge occurs. -/
theorem Reflection.spectrum (h : Reflection p H R) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2) (hC : C.card = 4)
    (hc : ∀ i, (C ∩ H i).Nonempty) (hn : ∀ e ∈ C, ∀ g ∈ C, 0 ≤ R e g) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ S : Finset E,
      (∑ e ∈ S, (covariance p (oddRows p H C) H e + s * covariance p (allRows p H C) H e)) ≤
        (51/80 - ((∑ i, oddRows p H C i) + s * ∑ i, allRows p H C i))/2 := by
  obtain ⟨f,hf,him⟩ := enumerate hC
  let B : Matrix (Fin 4) E ℝ := of fun j e => if e ∈ C then 0 else R (f j) e
  have hB (j e) : B j e = if e ∈ C then 0 else R (f j) e := rfl
  refine spectrum_of_block ?_ ?_ (full_cut h hc hf him) (complement_block h hf him hB) ?_ ?_ ?_
  · ext j k
    simp [h.1.apply (f j) (f k)]
  · exact fun j => h.2.2.1 _
  · linarith only [four_edges h h1 hf him]
  · linarith only [inclusion_det h hf him]
  intro e
  by_cases he : e ∈ C
  · refine Or.inl ⟨?_,interior_cov hx e he,?_⟩
    · linarith only [inside_sign h h1 hf him hC hn e he (hx e)]
    rw [← him] at he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact ⟨j,inside_drop h h1 hf him j (hx _)⟩
  have hb : Bᵀ e = fun j => R (f j) e := by ext j; simp [hB,he]
  right
  rw [hb]
  exact exterior_cov h h1 hf him e he (hx e)

/-- The affine bound applies to signed coefficients and prices that are
nonnegative only on the actual rows. -/
theorem Reflection.score (h : Reflection p H R) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2) (hC : C.card = 4)
    (hc : ∀ i, (C ∩ H i).Nonempty) (hn : ∀ e ∈ C, ∀ g ∈ C, 0 ≤ R e g) :
    ∃ r : I → ℝ, (∀ i, r i ≤ p i) ∧ (∀ i, oddRows p H C i ≤ r i) ∧
      ∀ S : Finset E, (∑ e ∈ S, covariance p r H e) ≤ (51/80 - ∑ i, r i)/2 := by
  obtain ⟨s,hs₀,hs₁,ht⟩ := h.spectrum h1 hx hC hc hn
  let r (i : I) := oddRows p H C i + s * allRows p H C i
  refine ⟨r,?_,?_,?_⟩
  · intro i
    by_cases ha : C ⊆ H i
    · have hk : crossings H C i = 4 := by rw [crossings,inter_eq_left.mpr ha,hC]
      simp only [r,oddRows,hk,show ¬ Odd 4 by decide,if_false,zero_add,allRows,if_pos ha]
      exact mul_le_of_le_one_left (hp i) hs₁
    unfold r oddRows allRows
    rw [if_neg ha,mul_zero,add_zero]
    split; exacts [le_rfl,hp i]
  · intro i
    apply le_add_of_nonneg_right
    exact mul_nonneg hs₀ (by unfold allRows; split; exacts [hp i,le_rfl])
  have hr (e : E) : mass r H e = mass (oddRows p H C) H e + s * mass (allRows p H C) H e := by
    unfold mass
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : e ∈ H i <;> simp [r,hi]
  have hsum : ∑ i, r i = (∑ i, oddRows p H C i) + s * ∑ i, allRows p H C i := by
    simp [r,sum_add_distrib,← mul_sum]
  intro S
  rw [hsum]
  refine le_trans (le_of_eq ?_) (ht S)
  exact sum_congr rfl fun e _ => by simp only [covariance,hr,hsum]; ring

/-- A cut can use its own orientation of the reflection. Every price on
a larger cut can depend on the row without restriction. -/
theorem reflection_prices {S : Type} [Fintype S] {D : S → Finset E}
    {y : S → I → ℝ} {w : E → ℝ}
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2)
    (h : Matroid.ExchangeProperty (Set.range fun i => (H i : Set E)))
    (hmin : ∀ s, (D s).card = 4 ∨ 6 ≤ (D s).card)
    (hc : ∀ s, (D s).card = 4 → ∀ i, (D s ∩ H i).Nonempty)
    (hr : ∀ s, (D s).card = 4 → ∃ R, Reflection p H R ∧
      ∀ e ∈ D s, ∀ g ∈ D s, 0 ≤ R e g)
    (hy : ∀ s i, 0 ≤ y s i)
    (ha : ∀ s, (D s).card = 4 →
      ∃ a : ℝ, ∃ v : E → ℝ, ∀ i, y s i = a + ∑ e ∈ H i, v e)
    (hpack : ∀ i e, (∑ s, if e ∈ D s then y s i else 0) ≤ w e) :
    (∑ i, p i * ((∑ e ∈ H i, w e) + ∑ s, if Odd (crossings H (D s) i) then y s i else 0)) +
      (∑ s, if (D s).card = 4 then 7/240 * (∑ i, p i * y s i) else 0) ≤
      2/3 * ∑ e, w e := by
  rw [show (7:ℝ)/240 = 2/3 - 51/80 by norm_num]
  refine affine_prices hp h1 hx h hmin (51/80) ?_ hy ha hpack
  intro s hs
  obtain ⟨R,hR,hn⟩ := hr s hs
  exact hR.score hp h1 hx hs (hc s hs) hn

#print axioms Reflection.spectrum
#print axioms Reflection.score
#print axioms reflection_prices

end CutLaw
