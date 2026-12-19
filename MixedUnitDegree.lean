import MixedAxes
import SquareStates

/-!
# Unit degree for mixed square and triangle points

Each square or triangle city has one unit neighbor. Each other city has two.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T]
    [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

private def previous (p : Bool × Bool) : Bool × Bool := next (next (next p))

private theorem next_previous (p : Bool × Bool) : next (previous p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem next_ne_previous (p : Bool × Bool) : next p ≠ previous p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

omit [Fintype I] in
theorem Frame.unit_value (h : Frame v x) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hw : 1 ≤ x u w) : x u w = 1 := by
  have huw : u ≠ w := by
    intro he
    subst w
    rw [h.feasible.diag_zero] at hw
    linarith
  exact le_antisymm (HalfCuts.subtour_edge_le_one hn h.feasible huw) hw

omit [Fintype I] [Fintype T] in
private theorem Mixed.entry (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (u w : V) :
    x u w = (if 1 ≤ x u w then 1 else 0) +
      if 0 < x u w ∧ x u w < 1 then 1 / 2 else 0 := by
  by_cases hu : 1 ≤ x u w
  · rw [h.unit_value hn hu]
    norm_num
  rw [if_neg hu]
  by_cases hp : 0 < x u w
  · have hl : x u w < 1 := lt_of_not_ge hu
    rw [h.frac_eq hp hl]
    norm_num
  have hz := le_antisymm (le_of_not_gt hp) (h.feasible.nonneg u w)
  simp [hz]

omit [Fintype I] [Fintype T] in
private theorem Mixed.square_fractional_neighbors (h : Mixed v t x) (i : I)
    (p : Bool × Bool) :
    (univ.filter fun w => 0 < x (v (i, p)) w ∧ x (v (i, p)) w < 1).card = 2 := by
  classical
  have hs : (univ.filter fun w => 0 < x (v (i, p)) w ∧ x (v (i, p)) w < 1) =
      {v (i, next p), v (i, previous p)} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp,hl⟩
      rcases h.support _ _ hp hl with
        ⟨j,q,⟨hu,hw⟩ | ⟨hu,hw⟩⟩ | ⟨j,q,r,hqr,hu,hw⟩
      · have he := h.injective hu
        have hji : j = i := (congrArg Prod.fst he).symm
        have hqp : q = p := (congrArg Prod.snd he).symm
        subst j
        subst q
        exact Or.inl hw
      · have he := h.injective hu
        have hji : j = i := congrArg Prod.fst he.symm
        have hq : q = previous p := by
          rcases p with ⟨p₁,p₂⟩
          rcases q with ⟨q₁,q₂⟩
          cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
            simp [next, previous] at he ⊢
        subst j
        exact Or.inr (hw.trans (congrArg (fun z => v (i,z)) hq))
      exact (h.apart (i,p) (j,q) hu).elim
    rintro (rfl | rfl)
    · rw [h.half]
      norm_num
    have hh := h.half i (previous p)
    rw [next_previous] at hh
    rw [h.feasible.symm,hh]
    norm_num
  rw [hs]
  apply card_pair
  intro he
  exact next_ne_previous p (congrArg Prod.snd (h.injective he))

omit [Fintype I] [Fintype T] in
private theorem Mixed.triangle_fractional_neighbors (h : Mixed v t x) (i : T) (p : Fin 3) :
    (univ.filter fun w => 0 < x (t (i, p)) w ∧ x (t (i, p)) w < 1).card = 2 := by
  classical
  have hs : (univ.filter fun w => 0 < x (t (i, p)) w ∧ x (t (i, p)) w < 1) =
      (univ.erase p).image (fun q => t (i,q)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase]
    constructor
    · rintro ⟨hp,hl⟩
      rcases h.support _ _ hp hl with
        ⟨j,q,⟨hu,hw⟩ | ⟨hu,hw⟩⟩ | ⟨j,q,r,hqr,hu,hw⟩
      · exact (h.apart (j,q) (i,p) hu.symm).elim
      · exact (h.apart (j,next q) (i,p) hu.symm).elim
      have he := h.unique hu
      have hji : j = i := (congrArg Prod.fst he).symm
      have hqp : q = p := (congrArg Prod.snd he).symm
      subst j
      subst q
      exact ⟨r,⟨hqr.symm,True.intro⟩,hw.symm⟩
    rintro ⟨q,⟨hqp,_⟩,rfl⟩
    rw [h.tri i p q hqp.symm]
    norm_num
  rw [hs,card_image_of_injective]
  · simp
  intro q r he
  exact congrArg Prod.snd (h.unique he)

omit [Fintype I] [Fintype T] in
private theorem Mixed.outside_fractional_neighbors (h : Mixed v t x) {u : V}
    (hv : u ∉ Set.range v) (ht : u ∉ Set.range t) :
    (univ.filter fun w => 0 < x u w ∧ x u w < 1).card = 0 := by
  classical
  rw [card_eq_zero]
  apply eq_empty_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨_,hp,hl⟩ := mem_filter.mp hw
  rcases h.support _ _ hp hl with
    ⟨i,p,⟨hu,_⟩ | ⟨hu,_⟩⟩ | ⟨i,p,q,_,hu,_⟩
  · exact hv ⟨(i,p),hu.symm⟩
  · exact hv ⟨(i,next p),hu.symm⟩
  exact ht ⟨(i,p),hu.symm⟩

theorem Mixed.unit_degree (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (u : V) :
    (univ.filter fun w => 1 ≤ x u w).card =
      if u ∈ Set.range v ∨ u ∈ Set.range t then 1 else 2 := by
  classical
  have hr := h.feasible.row_sum u
  have hsum : (∑ w, x u w) =
      ((univ.filter fun w => 1 ≤ x u w).card : ℝ) +
        ((univ.filter fun w => 0 < x u w ∧ x u w < 1).card : ℝ) / 2 := by
    rw [sum_congr rfl (fun w _ => h.entry hn u w),sum_add_distrib]
    simp only [sum_ite, sum_const_zero, sum_const, card_univ, Nat.cast_ofNat]
    ring
  rw [hsum] at hr
  by_cases hv : u ∈ Set.range v
  · obtain ⟨⟨i,p⟩,rfl⟩ := hv
    rw [h.square_fractional_neighbors] at hr
    rw [if_pos (Or.inl (Set.mem_range_self (i,p)))]
    norm_num at hr
    have hc : ((univ.filter fun w => 1 ≤ x (v (i,p)) w).card : ℝ) = 1 := by
      linarith
    exact_mod_cast hc
  by_cases ht : u ∈ Set.range t
  · obtain ⟨⟨i,p⟩,rfl⟩ := ht
    rw [h.triangle_fractional_neighbors] at hr
    rw [if_pos (Or.inr (Set.mem_range_self (i,p)))]
    norm_num at hr
    have hc : ((univ.filter fun w => 1 ≤ x (t (i,p)) w).card : ℝ) = 1 := by
      linarith
    exact_mod_cast hc
  rw [h.outside_fractional_neighbors hv ht] at hr
  rw [if_neg (not_or_intro hv ht)]
  norm_num at hr
  exact_mod_cast hr

#print axioms Mixed.unit_degree

end
end SquareAxes
