import RecolorPrice

/-!
# The price of a connection when the other colors are known

Select two orders of the live edges. When an edge has color zero,
some other edges must have color one. Include these edges before
the price calculation for color one. Exclude them for color zero.
Different edges can use the same information.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [DecidableEq E] {a b : E → ℕ} {D : Finset E}

private theorem sum_in_order (f : Finset E → ℝ) (ha : Function.Injective a) (S : Finset E) :
    (∑ e ∈ S, (f (S.filter fun t => a t < a e) - f (insert e (S.filter fun t => a t < a e)))) =
      f ∅ - f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨e,he,hmax⟩ := exists_max_image S a h
    have heq : (S.filter fun t => a t < a e) = S.erase e := by
      ext t
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨ha.ne_iff.mp h.2.ne,h.1⟩,
        fun h => ⟨h.2,lt_of_le_of_ne (hmax t h.2) (ha.ne h.1)⟩⟩
    have hprior (t) (ht : t ∈ S.erase e) :
        (S.filter fun j => a j < a t) = (S.erase e).filter fun j => a j < a t := by
      ext j
      rw [mem_filter,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨ha.ne_iff.mp (h.2.trans_le (hmax t (mem_erase.mp ht).2)).ne,h.1⟩,h.2⟩,
        fun h => ⟨h.1.2,h.2⟩⟩
    rw [← sum_erase_add _ _ he,heq,insert_erase he]
    have hmain := ih (S.erase e) (erase_ssubset he)
    rw [sum_congr rfl (fun t ht => by rw [hprior t ht] : ∀ t ∈ S.erase e,
        f (S.filter fun j => a j < a t) - f (insert t (S.filter fun j => a j < a t)) =
        f ((S.erase e).filter fun j => a j < a t) - f (insert t ((S.erase e).filter fun j => a j < a t))),
      hmain]
    ring

variable [Fintype E] {G : E → V × V} {w : E → ℝ} {N : E → Finset E}

private theorem price_drop (hall : Connected G univ) (w : E → ℝ) (e : E)
    {S T : Finset E} (h : S ⊆ T) :
    fee G w T - fee G w (insert e T) ≤ fee G w S - fee G w (insert e S) := by
  have hh := fee_union (w := w) hall S T {e} h
  rw [union_comm S,union_comm T,← insert_eq,← insert_eq] at hh
  linarith only [hh]

/-- In one row charge the edges of color zero that are not in D.
A forced edge can help in both orders and at more than one position. -/
theorem forced_fee_row (hall : Connected G univ) (w : E → ℝ)
    (ha : Function.Injective a) (hb : Function.Injective b) {y : E → Bool}
    (hz : ∀ e ∈ D, y e = false)
    (hN : ∀ e ∈ Dᶜ, y e = false → N e ⊆ color y true) :
    let T (e : E) := (Dᶜ.filter fun t => a t < a e) ∪ N e
    let S (e : E) := D ∪ ((Dᶜ.filter fun t => b t < b e) \ N e)
    let d (A : Finset E) (e : E) := fee G w A - fee G w (insert e A)
    (∑ c, fee G w (color y c)) ≤ fee G w Dᶜ + fee G w D +
      ∑ e ∈ Dᶜ, if y e then 0 else d (T e) e - d (S e) e := by
  intro T S d
  let Z := Dᶜ.filter fun e => ¬ y e = true
  let Y := color y true
  have ht : Y ∪ Z = Dᶜ := by
    ext e
    by_cases he : e ∈ D <;> simp [Y,color,Z,he,hz]
  have hf : D ∪ Z = color y false := by
    ext e
    by_cases he : e ∈ D <;> simp [color,Z,he,hz]
  have h₁ := sum_in_order (fun A => fee G w (Y ∪ A)) ha Z
  have h₀ := sum_in_order (fun A => fee G w (D ∪ A)) hb Z
  simp only [union_empty,ht,hf,union_insert] at h₁ h₀
  have hc : (∑ e ∈ Dᶜ, if y e then 0 else d (T e) e - d (S e) e) =
      ∑ e ∈ Z, (d (T e) e - d (S e) e) := by
    simp only [Z,sum_filter,ite_not]
  rw [hc,Fintype.sum_bool]
  have hh : (∑ e ∈ Z, (d (Y ∪ Z.filter (fun t => a t < a e)) e -
      d (D ∪ Z.filter (fun t => b t < b e)) e)) ≤ ∑ e ∈ Z, (d (T e) e - d (S e) e) := by
    refine sum_le_sum fun e he => ?_
    have he' := mem_filter.mp he
    have hn := hN e he'.1 (Bool.eq_false_of_not_eq_true he'.2)
    refine sub_le_sub (price_drop hall w e ?_) (price_drop hall w e ?_)
    · intro t ht'
      rcases mem_union.mp ht' with hp|hp
      · by_cases hh' : y t = true
        · exact mem_union_left _ (by simp [Y,color,hh'])
        have hx := mem_filter.mp hp
        exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx.1,hh'⟩,hx.2⟩)
      exact mem_union_left _ (hn hp)
    · apply union_subset_union (Subset.refl _)
      intro t ht'
      obtain ⟨ht₁,ht₂⟩ := mem_filter.mp ht'
      have hx := mem_filter.mp ht₁
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx.1,ht₂⟩,fun h => hx.2 (mem_filter.mp (hn h)).2⟩
  rw [sum_sub_distrib] at hh
  unfold d at hh ⊢
  linarith only [h₁,h₀,hh]

variable [Fintype I] {p : I → ℝ} {y : I → E → Bool}

/-- A discount for overlapping sets of forced edges in two independent
orders. Each summand in the discount is nonnegative. -/
theorem forced_fee (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hp : p ∈ stdSimplex ℝ I) (hz : ∀ e ∈ D, ∀ i, y i e = false)
    (hf : ∀ e, (∑ i, if y i e then p i else 0) = if e ∈ D then 0 else 2/3)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hN : ∀ i, 0 < p i → ∀ e ∈ Dᶜ, y i e = false → N e ⊆ color (y i) true) :
    let T (e : E) := Dᶜ.filter fun t => a t < a e
    let S (e : E) := Dᶜ.filter fun t => b t < b e
    let d (A : Finset E) (e : E) := fee G w A - fee G w (insert e A)
    let R := ∑ e ∈ Dᶜ, ((d (T e) e - d (T e ∪ N e) e) +
      (d (D ∪ (S e \ N e)) e - d (D ∪ S e) e))
    0 ≤ R ∧ 6 * (∑ i, p i * ∑ c, fee G w (color (y i) c)) + 2 * R ≤
      2 * fee G w ∅ + 4 * (fee G w D + fee G w Dᶜ) := by
  intro T S d R
  constructor
  · apply sum_nonneg
    intro e _
    exact add_nonneg (sub_nonneg.mpr (price_drop hall w e subset_union_left))
      (sub_nonneg.mpr (price_drop hall w e (union_subset_union (Subset.refl _) sdiff_subset)))
  let c (e : E) := d (T e ∪ N e) e - d (D ∪ (S e \ N e)) e
  have hu : (∑ i, p i * ∑ t, fee G w (color (y i) t)) ≤
      ∑ i, p i * (fee G w Dᶜ + fee G w D + ∑ e ∈ Dᶜ, if y i e then 0 else c e) := by
    refine sum_le_sum fun i _ => ?_
    rcases (hp.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    exact mul_le_mul_of_nonneg_left
      (forced_fee_row hall w ha hb (fun e he => hz e he i) (hN i hi)) hi.le
  have hm (e) (he : e ∈ Dᶜ) :
      (∑ i, p i * (if y i e then 0 else c e)) = (1/3) * c e := by
    have hh (i) : p i * (if y i e then 0 else c e) =
        (p i - if y i e then p i else 0) * c e := by
      cases hi : y i e <;> simp [hi]
    simp only [hh,← sum_mul,sum_sub_distrib,hp.2,hf,if_neg (mem_compl.mp he)]
    ring
  rw [show (∑ i, p i * (fee G w Dᶜ + fee G w D + ∑ e ∈ Dᶜ, if y i e then 0 else c e)) =
      fee G w Dᶜ + fee G w D + (1/3) * ∑ e ∈ Dᶜ, c e by
    simp only [mul_add,sum_add_distrib,← sum_mul,hp.2,one_mul,mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl hm] at hu
  have ht : (∑ e ∈ Dᶜ, d (T e) e) = fee G w ∅ - fee G w Dᶜ :=
    sum_in_order (fee G w) ha _
  have hs : (∑ e ∈ Dᶜ, d (D ∪ S e) e) = fee G w D := by
    simpa only [union_empty,union_compl,fee_zero hall hw,sub_zero,union_insert] using
      sum_in_order (fun A => fee G w (D ∪ A)) hb Dᶜ
  simp only [R,c,sum_add_distrib,sum_sub_distrib] at hu ⊢
  linarith only [ht,hs,hu]

#print axioms forced_fee
end
end RailBridge.Paired
