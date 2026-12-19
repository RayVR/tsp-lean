import MixedAxes
import SquareSeparation

/-!
# Unit edges at mixed cap cities

Each triangle or square city has one incident unit edge.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V]
  {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

def previous (p : Bool × Bool) : Bool × Bool := next (next (next p))

private theorem next_previous (p : Bool × Bool) : next (previous p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem previous_ne (p : Bool × Bool) : previous p ≠ p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem next_ne_previous (p : Bool × Bool) : next p ≠ previous p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem Mixed.unit_value (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hw : 1 ≤ x u w) : x u w = 1 := by
  have huw : u ≠ w := by
    intro he
    subst w
    rw [h.feasible.diag_zero] at hw
    linarith
  exact le_antisymm (HalfCuts.subtour_edge_le_one hn h.feasible huw) hw

private theorem Mixed.square_row (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : I) (p : Bool × Bool) (w : V) :
    x (v (i,p)) w =
      (if 1 ≤ x (v (i,p)) w then 1 else 0) +
      (if w = v (i,next p) then 1 / 2 else 0) +
      (if w = v (i,previous p) then 1 / 2 else 0) := by
  classical
  by_cases hu : 1 ≤ x (v (i,p)) w
  · rw [h.unit_value hn hu]
    have hn₁ : w ≠ v (i,next p) := by
      intro he
      subst w
      rw [h.half] at hu
      norm_num at hu
    have hn₂ : w ≠ v (i,previous p) := by
      intro he
      subst w
      have hpv := h.half i (previous p)
      rw [next_previous] at hpv
      rw [h.feasible.symm, hpv] at hu
      norm_num at hu
    simp [hn₁,hn₂]
  rw [if_neg hu]
  by_cases hn₁ : w = v (i,next p)
  · subst w
    rw [h.half]
    have he : v (i,next p) ≠ v (i,previous p) := by
      intro he
      exact next_ne_previous p (congrArg Prod.snd (h.injective he))
    simp [he]
  by_cases hn₂ : w = v (i,previous p)
  · subst w
    have heq : x (v (i,p)) (v (i,previous p)) = 1 / 2 := by
      have hpv := h.half i (previous p)
      rw [next_previous] at hpv
      rw [h.feasible.symm, hpv]
    rw [heq]
    have he : v (i,previous p) ≠ v (i,next p) := by
      intro he
      exact next_ne_previous p (congrArg Prod.snd (h.injective he.symm))
    simp [he]
  have hz : x (v (i,p)) w = 0 := by
    apply le_antisymm _ (h.feasible.nonneg _ _)
    apply le_of_not_gt
    intro hpos
    rcases h.support _ _ hpos (lt_of_not_ge hu) with hs | ht
    · obtain ⟨j,q,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ := hs
      · have he := h.injective ha
        have hij : j = i := (congrArg Prod.fst he).symm
        have hpq : q = p := (congrArg Prod.snd he).symm
        subst j
        subst q
        exact hn₁ hb
      · have he := h.injective ha
        have hji : j = i := congrArg Prod.fst he.symm
        subst j
        have hpq : q = previous p := by
          rcases p with ⟨p₁,p₂⟩
          rcases q with ⟨q₁,q₂⟩
          cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
            simp [next,previous] at he ⊢
        exact hn₂ (hb.trans (congrArg (fun r => v (i,r)) hpq))
    · obtain ⟨j,q,r,_,ha,_⟩ := ht
      exact h.apart (i,p) (j,q) ha
  simp [hz,hn₁,hn₂]

theorem Mixed.square_unit_degree (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : I) (p : Bool × Bool) :
    (univ.filter fun w => 1 ≤ x (v (i,p)) w).card = 1 := by
  have hr := h.feasible.row_sum (v (i,p))
  have hs : (∑ w, x (v (i,p)) w) =
      ((univ.filter fun w => 1 ≤ x (v (i,p)) w).card : ℝ) + 1 := by
    rw [sum_congr rfl (fun w _ => h.square_row hn i p w),
      sum_add_distrib,sum_add_distrib]
    simp
    ring
  rw [hs] at hr
  exact_mod_cast (show ((univ.filter fun w => 1 ≤ x (v (i,p)) w).card : ℝ) = 1 by
    linarith)

theorem Mixed.square_unit_neighbor (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : I) (p : Bool × Bool) :
    ∃ w, 1 ≤ x (v (i,p)) w ∧ ∀ z, 1 ≤ x (v (i,p)) z → z = w := by
  obtain ⟨w,hw⟩ := card_eq_one.mp (h.square_unit_degree hn i p)
  refine ⟨w,?_,?_⟩
  · have : w ∈ univ.filter fun z => 1 ≤ x (v (i,p)) z := by simp [hw]
    exact (mem_filter.mp this).2
  · intro z hz
    have : z ∈ univ.filter fun y => 1 ≤ x (v (i,p)) y := mem_filter.mpr ⟨mem_univ _,hz⟩
    simpa [hw] using this

theorem Mixed.square_support_at (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : I) (p : Bool × Bool) {w : V} (hw : 0 < x (v (i,p)) w) :
    1 ≤ x (v (i,p)) w ∨ w = v (i,next p) ∨ w = v (i,previous p) := by
  by_contra ha
  push_neg at ha
  have hr := h.square_row hn i p w
  have hnle : ¬1 ≤ x (v (i,p)) w := not_le_of_gt ha.1
  simp [hnle,ha.2.1,ha.2.2] at hr
  linarith

theorem Mixed.square_cross_sum (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (f : V → Bool) (hu : ∀ a b, 1 ≤ x a b → f a = f b)
    (i : I) (p : Bool × Bool)
    (hp : ∀ q, q ≠ p → view v f i q = !view v f i p) :
    ∑ w, fee f (v (i,p)) w * x (v (i,p)) w = 1 := by
  rw [sum_congr rfl (fun w _ => by rw [h.square_row hn i p w])]
  simp only [mul_add,sum_add_distrib]
  have hunit : (∑ w, fee f (v (i,p)) w *
      if 1 ≤ x (v (i,p)) w then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro w _
    by_cases hw : 1 ≤ x (v (i,p)) w
    · rw [if_pos hw]
      simp [fee,hu _ _ hw]
    · simp [hw]
  rw [hunit,zero_add]
  have hn₁ : next p ≠ p := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> decide
  have hn₂ : previous p ≠ p := previous_ne p
  have hf₁ : fee f (v (i,p)) (v (i,next p)) = 1 := by
    simp only [fee]
    rw [if_pos]
    change view v f i p ≠ view v f i (next p)
    rw [hp (next p) hn₁]
    cases view v f i p <;> decide
  have hf₂ : fee f (v (i,p)) (v (i,previous p)) = 1 := by
    simp only [fee]
    rw [if_pos]
    change view v f i p ≠ view v f i (previous p)
    rw [hp (previous p) hn₂]
    cases view v f i p <;> decide
  simp [hf₁,hf₂]
  norm_num

private theorem Mixed.triangle_row (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : T) (p : Fin 3) (w : V) :
    x (t (i,p)) w = (if 1 ≤ x (t (i,p)) w then 1 else 0) +
      ∑ q : Fin 3, if q ≠ p ∧ w = t (i,q) then 1 / 2 else 0 := by
  classical
  by_cases hu : 1 ≤ x (t (i,p)) w
  · rw [h.unit_value hn hu]
    have hz (q : Fin 3) (hq : q ≠ p) : w ≠ t (i,q) := by
      intro he
      subst w
      rw [h.tri i p q hq.symm] at hu
      norm_num at hu
    norm_num
    apply sum_eq_zero
    intro q _
    split
    · rename_i hq
      exact (hz q hq.1 hq.2).elim
    · rfl
  rw [if_neg hu]
  by_cases hw : ∃ q : Fin 3, q ≠ p ∧ w = t (i,q)
  · obtain ⟨q,hqp,rfl⟩ := hw
    rw [h.tri i p q hqp.symm]
    rw [sum_eq_single q]
    · simp [hqp]
    · intro r _ hr
      have hne : t (i,q) ≠ t (i,r) := by
        intro he
        exact hr (congrArg (fun z => z.2) (h.unique he).symm)
      simp [hne]
    · simp
  have hz : x (t (i,p)) w = 0 := by
    apply le_antisymm _ (h.feasible.nonneg _ _)
    apply le_of_not_gt
    intro hpos
    rcases h.support _ _ hpos (lt_of_not_ge hu) with hs | ht
    · obtain ⟨j,q,⟨ha,_⟩ | ⟨ha,_⟩⟩ := hs
      · exact h.apart (j,q) (i,p) ha.symm
      · exact h.apart (j,next q) (i,p) ha.symm
    · obtain ⟨j,q,r,hqr,ha,hb⟩ := ht
      have he := h.unique ha
      have hji : j = i := congrArg Prod.fst he.symm
      have hqp : q = p := congrArg Prod.snd he.symm
      subst j
      subst q
      apply hw
      refine ⟨r,hqr.symm,?_⟩
      exact hb
  rw [hz]
  rw [zero_add]
  symm
  apply sum_eq_zero
  intro q _
  split
  · rename_i hq
    exact (hw ⟨q,hq.1,hq.2⟩).elim
  · rfl

theorem Mixed.triangle_unit_degree (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : T) (p : Fin 3) :
    (univ.filter fun w => 1 ≤ x (t (i,p)) w).card = 1 := by
  have hr := h.feasible.row_sum (t (i,p))
  have hs : (∑ w, x (t (i,p)) w) =
      ((univ.filter fun w => 1 ≤ x (t (i,p)) w).card : ℝ) + 1 := by
    rw [sum_congr rfl (fun w _ => h.triangle_row hn i p w),sum_add_distrib,
      sum_comm]
    have hhalf (q : Fin 3) :
        (∑ w, if q ≠ p ∧ w = t (i,q) then (1 / 2 : ℝ) else 0) =
          if q ≠ p then 1 / 2 else 0 := by
      by_cases hqp : q ≠ p
      · simp [hqp]
      · simp [hqp]
    rw [sum_congr rfl (fun q _ => hhalf q)]
    simp only [sum_ite, sum_const_zero, add_zero]
    have hc : (univ.erase p).card = 2 := by simp
    have hf : (univ.filter fun q : Fin 3 => q ≠ p).card = 2 := by
      rw [show (univ.filter fun q : Fin 3 => q ≠ p) = univ.erase p by ext q; simp]
      exact hc
    rw [sum_const,sum_const]
    simp only [nsmul_eq_mul]
    rw [hf]
    norm_num
  rw [hs] at hr
  exact_mod_cast (show ((univ.filter fun w => 1 ≤ x (t (i,p)) w).card : ℝ) = 1 by
    linarith)

theorem Mixed.triangle_unit_neighbor (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : T) (p : Fin 3) :
    ∃ w, 1 ≤ x (t (i,p)) w ∧ ∀ z, 1 ≤ x (t (i,p)) z → z = w := by
  obtain ⟨w,hw⟩ := card_eq_one.mp (h.triangle_unit_degree hn i p)
  refine ⟨w,?_,?_⟩
  · have : w ∈ univ.filter fun z => 1 ≤ x (t (i,p)) z := by simp [hw]
    exact (mem_filter.mp this).2
  · intro z hz
    have : z ∈ univ.filter fun y => 1 ≤ x (t (i,p)) y := mem_filter.mpr ⟨mem_univ _,hz⟩
    simpa [hw] using this

theorem Mixed.triangle_support_at (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (i : T) (p : Fin 3) {w : V} (hw : 0 < x (t (i,p)) w) :
    1 ≤ x (t (i,p)) w ∨ ∃ q, q ≠ p ∧ w = t (i,q) := by
  by_contra ha
  push_neg at ha
  have hr := h.triangle_row hn i p w
  have hs : (∑ q : Fin 3, if q ≠ p ∧ w = t (i,q) then (1 / 2 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro q _
    by_cases hqp : q = p
    · simp [hqp]
    · simp [hqp,ha.2 q hqp]
  rw [hs] at hr
  have hnle : ¬1 ≤ x (t (i,p)) w := not_le_of_gt ha.1
  simp [hnle] at hr
  linarith

theorem Mixed.triangle_cross_sum (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    (f : V → Bool) (hu : ∀ a b, 1 ≤ x a b → f a = f b)
    (i : T) (p : Fin 3) (hp : ∀ q, q ≠ p → f (t (i,q)) = !f (t (i,p))) :
    ∑ w, fee f (t (i,p)) w * x (t (i,p)) w = 1 := by
  rw [sum_congr rfl (fun w _ => by rw [h.triangle_row hn i p w])]
  simp only [mul_add,sum_add_distrib,mul_sum]
  have hunit : (∑ w, fee f (t (i,p)) w *
      if 1 ≤ x (t (i,p)) w then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro w _
    by_cases hw : 1 ≤ x (t (i,p)) w
    · rw [if_pos hw]
      simp [fee,hu _ _ hw]
    · simp [hw]
  rw [hunit,zero_add]
  rw [sum_comm]
  have hs (q : Fin 3) :
      (∑ w, fee f (t (i,p)) w *
        if q ≠ p ∧ w = t (i,q) then (1 / 2 : ℝ) else 0) =
        if q ≠ p then 1 / 2 else 0 := by
    by_cases hqp : q ≠ p
    · have hf : fee f (t (i,p)) (t (i,q)) = 1 := by
        simp only [fee]
        rw [if_pos]
        rw [hp q hqp]
        cases f (t (i,p)) <;> decide
      simp [hqp,hf]
    · simp [hqp]
  rw [sum_congr rfl (fun q _ => hs q)]
  have hc : (univ.filter fun q : Fin 3 => q ≠ p).card = 2 := by
    rw [show (univ.filter fun q : Fin 3 => q ≠ p) = univ.erase p by ext q; simp]
    simp
  simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
  rw [hc]
  norm_num

end
end SquareAxes
