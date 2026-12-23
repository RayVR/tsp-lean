import Prescribed.Patterns
import PairCore

/-!
# Charge a prescribed walk in one atom

All interior edges of the atom have the same price.
Other vertices can have arbitrary nonnegative prices.
A contraction can create loops. Only the edges with distinct endpoints have a cost.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}


private theorem charged_loopless {b : ℝ} {w : E → ℝ} (hb : 0 ≤ b)
    (hw : ∀ e, w e = if e ∈ star g r then 0 else b)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) :
    ChargedWalks g r w b := by
  intro p hp hpr P hP hPeven
  obtain ⟨q, hq, Y, F, heven, hroot, hFroot, haway, hlength, hcharge⟩ :=
    prescribed_patterns hg hl h6 hn r P hP hPeven
  have hYweight (i : Fin (3 * q)) :
      (∑ e ∈ Y i, w e) = b * ((Y i \ star g r).card : ℝ) := by
    simp_rw [hw]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul,
      mul_comm, sdiff_eq_filter]
  have hFweight (i : Fin (3 * q)) :
      (∑ e ∈ F i, w e) = b * ((F i).card : ℝ) := by
    calc
      _ = ∑ _e ∈ F i, b := by
        apply sum_congr rfl
        intro e he
        rw [hw, if_neg (disjoint_left.mp (hFroot i) he)]
      _ = b * ((F i).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
  let cost (i : Fin (3 * q)) :=
    3 * ((∑ e ∈ Y i, w e) + 2 * ∑ e ∈ F i, w e) + b +
      ∑ v, p v * (portCharge (Y i ∩ star g v).card : ℝ)
  let bound := 2 * (∑ e, w e) + b * (portCharge P.card : ℝ) + ∑ v, p v
  have htotalWeight : (∑ e, w e) = b * ((univ \ star g r).card : ℝ) := by
    simp_rw [hw]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul,
      mul_comm, sdiff_eq_filter]
  have hlengthReal :
      ((∑ i, (((Y i \ star g r).card + 2 * (F i).card : ℕ) : ℝ)) + q) ≤
        q * (2 * ((univ \ star g r).card : ℝ) + portCharge P.card) := by
    exact_mod_cast hlength
  have hcostSum :
      (∑ i, (3 * ((∑ e ∈ Y i, w e) + 2 * ∑ e ∈ F i, w e) + b)) ≤
        ∑ _i : Fin (3 * q),
          (2 * (∑ e, w e) + b * (portCharge P.card : ℝ)) := by
    simp_rw [hYweight, hFweight]
    have hm := mul_le_mul_of_nonneg_left hlengthReal (show 0 ≤ 3 * b by positivity)
    calc
      (∑ i, (3 * (b * ((Y i \ star g r).card : ℝ) +
          2 * (b * ((F i).card : ℝ))) + b)) =
          3 * b * ((∑ i, (((Y i \ star g r).card +
            2 * (F i).card : ℕ) : ℝ)) + q) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [sum_add_distrib]
        simp_rw [mul_add]
        rw [sum_add_distrib]
        simp only [← mul_sum]
        ring
      _ ≤ 3 * b * ((q : ℝ) *
          (2 * ((univ \ star g r).card : ℝ) + portCharge P.card)) := hm
      _ = ∑ _i : Fin (3 * q),
          (2 * (∑ e, w e) + b * (portCharge P.card : ℝ)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, htotalWeight]
        push_cast
        ring
  have hchargeSum :
      (∑ i, ∑ v, p v * (portCharge (Y i ∩ star g v).card : ℝ)) ≤
        ∑ _i : Fin (3 * q), ∑ v, p v := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (∑ v, p v * ∑ i, (portCharge (Y i ∩ star g v).card : ℝ)) ≤
          ∑ v, p v * (3 * q : ℕ) := by
        apply sum_le_sum
        intro v _
        by_cases hvr : v = r
        · subst v
          simp [hpr]
        · apply mul_le_mul_of_nonneg_left _ (hp v)
          exact_mod_cast hcharge v hvr
      _ = (3 * q : ℕ) * ∑ v, p v := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        ring
  have hsum : (∑ i, cost i) ≤ ∑ _i : Fin (3 * q), bound := by
    unfold cost bound
    rw [sum_add_distrib,sum_add_distrib (f := fun _ : Fin (3*q) =>
      2 * (∑ e, w e) + b * (portCharge P.card : ℝ))]
    exact add_le_add hcostSum hchargeSum
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le
    (card_pos.mp (by rw [card_univ, Fintype.card_fin]; omega)) hsum
  refine ⟨Y i, F i, ?_, heven i, hroot i, hFroot i, haway i, ?_⟩
  · intro e he
    exact hl e
  · exact hi

theorem charged_of_trim {b : ℝ} {w : E → ℝ}
    (hw : ∀ e, (g e).1 = (g e).2 → w e = 0)
    (h : ChargedWalks
      (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.val) r
      (fun e => w e.val) b) :
    ChargedWalks g r w b := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun e : D => g e.val
  have hstar (v) : (star G v).image Subtype.val = star g v := star_trim_image v
  intro p hp hpr P hP hPeven
  let P' := (star G r).filter fun e => e.val ∈ P
  have hPimage : P'.image Subtype.val = P := by
    ext e
    constructor
    · intro he
      obtain ⟨d, hd, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hd).2
    · intro he
      have hes : e ∈ star g r := hP he
      rw [← hstar] at hes
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hes
      exact mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, he⟩, rfl⟩
  have hPsub : P' ⊆ star G r := filter_subset _ _
  have hPcard : P'.card = P.card := by
    rw [← card_image_of_injective _ Subtype.val_injective, hPimage]
  obtain ⟨X, F, hnonloop, hstate, hroot, hdisj, haway, hcost⟩ :=
    h p hp hpr P' hPsub (hPcard ▸ hPeven)
  refine ⟨X.image Subtype.val, F.image Subtype.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨d, _, rfl⟩ := mem_image.mp he
      exact d.property
    · obtain ⟨d, _, rfl⟩ := mem_image.mp he
      exact d.property
  · intro f
    rw [sum_image Subtype.val_injective.injOn]
    exact hstate f
  · rw [← hstar, ← image_inter _ _ Subtype.val_injective, hroot, hPimage]
  · rw [disjoint_left]
    intro e heF hes
    obtain ⟨d, hdF, rfl⟩ := mem_image.mp heF
    rw [← hstar] at hes
    obtain ⟨d', hd', heq⟩ := mem_image.mp hes
    have : d = d' := Subtype.val_injective heq.symm
    subst d'
    exact (disjoint_left.mp hdisj hdF hd')
  · intro f hf i j hi hj
    apply haway f
    · intro d hd hdi hdj
      apply hf d.val
      · rcases mem_union.mp hd with hd | hd
        · exact mem_union_left _ (mem_image_of_mem _ hd)
        · exact mem_union_right _ (mem_image_of_mem _ hd)
      · exact hdi
      · exact hdj
    · exact hi
    · exact hj
  · have hXstar (v) :
        ((X.image Subtype.val) ∩ star g v).card = (X ∩ star G v).card := by
      rw [← hstar, ← image_inter _ _ Subtype.val_injective,
        card_image_of_injective _ Subtype.val_injective]
    have htotal : (∑ d : D, w d.val) = ∑ e : E, w e := by
      rw [← sum_image Subtype.val_injective.injOn]
      refine sum_subset (subset_univ _) fun e _ he => ?_
      have heq : (g e).1 = (g e).2 := by
        by_contra hne
        exact he (mem_image.mpr ⟨⟨e, hne⟩, mem_univ _, rfl⟩)
      exact hw e heq
    rw [sum_image Subtype.val_injective.injOn,
      sum_image Subtype.val_injective.injOn]
    simp_rw [hXstar]
    rw [← hPcard, ← htotal]
    exact hcost

/-- The atom pays the price b for each internal edge. No root edge has a cost here. -/
theorem charged_atom (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    {b : ℝ} {w : E → ℝ} (hb : 0 ≤ b)
    (hw : ∀ e, w e = if (g e).1 = (g e).2 ∨ e ∈ star g r then 0 else b) :
    ChargedWalks g r w b := by
  refine charged_of_trim (fun e h => by simp [hw,h]) ?_
  refine charged_loopless hb ?_ (fun e => e.property) (trim_quartic hg) ?_ hn
  · intro e
    rw [hw]
    simp only [e.property,false_or,star,mem_filter,mem_univ,true_and]
  · intro T h₁ h₂
    rw [boundary_trim]
    exact h6 T h₁ h₂

#print axioms charged_atom

end
end RailBridge.Paired
