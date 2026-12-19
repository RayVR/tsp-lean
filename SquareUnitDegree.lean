import SquareStates

/-!
# Unit degree at square cities

A square city has one unit edge. Each other city has two unit edges.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

private def previous (p : Bool × Bool) : Bool × Bool := next (next (next p))

private theorem next_previous (p : Bool × Bool) : next (previous p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem previous_ne (p : Bool × Bool) : previous p ≠ p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

private theorem next_ne_previous (p : Bool × Bool) : next p ≠ previous p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

omit [Fintype I] [DecidableEq I] in
private theorem unit_value (h : Point v x) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hw : 1 ≤ x u w) : x u w = 1 := by
  have huw : u ≠ w := by
    intro he
    subst w
    rw [h.feasible.diag_zero] at hw
    linarith
  exact le_antisymm (HalfCuts.subtour_edge_le_one hn h.feasible huw) hw

omit [Fintype I] [DecidableEq I] in
private theorem square_row (h : Point v x) (hn : 3 ≤ Fintype.card V)
    (i : I) (p : Bool × Bool) (w : V) :
    x (v (i, p)) w =
      (if 1 ≤ x (v (i, p)) w then 1 else 0) +
      (if w = v (i, next p) then 1 / 2 else 0) +
      (if w = v (i, previous p) then 1 / 2 else 0) := by
  classical
  by_cases hu : 1 ≤ x (v (i, p)) w
  · rw [unit_value h hn hu]
    have hn₁ : w ≠ v (i, next p) := by
      intro he
      subst w
      rw [h.half] at hu
      norm_num at hu
    have hn₂ : w ≠ v (i, previous p) := by
      intro he
      subst w
      have hpv := h.half i (previous p)
      rw [next_previous] at hpv
      rw [h.feasible.symm, hpv] at hu
      norm_num at hu
    simp [hn₁, hn₂]
  rw [if_neg hu]
  by_cases hnext : w = v (i, next p)
  · subst w
    rw [h.half]
    have hne : v (i, next p) ≠ v (i, previous p) := by
      intro he
      exact next_ne_previous p (congrArg Prod.snd (h.injective he))
    simp [hne]
  by_cases hprevious : w = v (i, previous p)
  · subst w
    have heq : x (v (i, p)) (v (i, previous p)) = 1 / 2 := by
      have hpv := h.half i (previous p)
      rw [next_previous] at hpv
      rw [h.feasible.symm, hpv]
    rw [heq]
    have hne : v (i, previous p) ≠ v (i, next p) := by
      intro he
      exact next_ne_previous p (congrArg Prod.snd (h.injective he.symm))
    simp [hne]
  have hz : x (v (i, p)) w = 0 := by
    have hnot : ¬ 0 < x (v (i, p)) w := by
      intro hpos
      obtain ⟨j, q, hq | hq⟩ := h.support _ _ hpos (lt_of_not_ge hu)
      · obtain ⟨ha, hb⟩ := hq
        have he : (i, p) = (j, q) := h.injective ha
        have hij : j = i := (congrArg Prod.fst he).symm
        have hpq : q = p := (congrArg Prod.snd he).symm
        subst j
        subst q
        exact hnext hb
      · obtain ⟨ha, hb⟩ := hq
        have he : (i, p) = (j, next q) := h.injective ha
        have hpq : q = previous p := by
          rcases p with ⟨p₁, p₂⟩
          rcases q with ⟨q₁, q₂⟩
          cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
            simp [next, previous] at he ⊢
        have hji : j = i := congrArg Prod.fst he.symm
        subst j
        exact hprevious (hb.trans (congrArg (fun r => v (i, r)) hpq))
    exact le_antisymm (le_of_not_gt hnot) (h.feasible.nonneg _ _)
  simp [hz, hnext, hprevious]

omit [Fintype I] [DecidableEq I] in
private theorem outside_row (h : Point v x) (hn : 3 ≤ Fintype.card V)
    {u : V} (hu : u ∉ Set.range v) (w : V) :
    x u w = if 1 ≤ x u w then 1 else 0 := by
  classical
  by_cases hw : 1 ≤ x u w
  · rw [unit_value h hn hw]
    simp
  rw [if_neg hw]
  have hnot : ¬ 0 < x u w := by
    intro hpos
    obtain ⟨i, p, hp | hp⟩ := h.support _ _ hpos (lt_of_not_ge hw)
    · exact hu ⟨(i, p), hp.1.symm⟩
    · exact hu ⟨(i, next p), hp.1.symm⟩
  exact le_antisymm (le_of_not_gt hnot) (h.feasible.nonneg _ _)

omit [DecidableEq I] in
theorem Point.unit_degree (h : Point v x) (hn : 3 ≤ Fintype.card V) (u : V) :
    (univ.filter fun w => 1 ≤ x u w).card =
      if u ∈ Set.range v then 1 else 2 := by
  classical
  by_cases hu : u ∈ Set.range v
  · obtain ⟨⟨i, p⟩, rfl⟩ := hu
    have hr := h.feasible.row_sum (v (i, p))
    have hsum : (∑ w, x (v (i, p)) w) =
        ((univ.filter fun w => 1 ≤ x (v (i, p)) w).card : ℝ) + 1 := by
      rw [sum_congr rfl (fun w _ => square_row h hn i p w),
        sum_add_distrib, sum_add_distrib]
      simp
      ring
    rw [hsum] at hr
    rw [if_pos (Set.mem_range_self (i, p))]
    exact_mod_cast (show ((univ.filter fun w => 1 ≤ x (v (i, p)) w).card : ℝ) = 1 by
      linarith)
  have hr := h.feasible.row_sum u
  have hsum : (∑ w, x u w) =
      ((univ.filter fun w => 1 ≤ x u w).card : ℝ) := by
    rw [sum_congr rfl (fun w _ => outside_row h hn hu w)]
    simp
  rw [hsum] at hr
  simp [hu]
  exact_mod_cast hr

#print axioms Point.unit_degree

end
end SquareAxes
