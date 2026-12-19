import ParityCharacter

/-!
# Half-integer cut weights from a tour budget

A tour budget with factor 2 gives an even edge set and a repair edge set.
Give each repair edge weight one. Give the other edges of the even set weight one half.
Each nonconstant cut has total weight 1 or more.
-/

namespace RailBridge

open Finset

/-- Half of a two-edge-connected multigraph costs no more than the budget. -/
theorem tour_two_edges {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (r : V) (hall : Connected g univ) (a : E → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ht : TourBudget g r (fun i => 2 * a i)) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ b : E → ℝ,
      (∀ i, b i = 0 ∨ b i = 1 / 2 ∨ b i = 1) ∧
      (∀ f : V → Bool, (∃ x y, f x ≠ f y) →
        1 ≤ ∑ i, if f (g i).1 ≠ f (g i).2 then b i else 0) ∧
      (∑ i, b i * w i) ≤ ∑ i, a i * w i := by
  obtain ⟨s, F, he, hc, hcost⟩ :=
    priced_parity r hall (fun i => mul_nonneg (by norm_num) (ha i)) ht w hw
  let b : E → ℝ := fun i => if i ∈ F then 1 else if i ∈ s then 1 / 2 else 0
  have hb0 (i : E) : 0 ≤ b i := by
    dsimp only [b]
    split_ifs <;> norm_num
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i
    dsimp only [b]
    split_ifs <;> simp
  · intro f ⟨x, y, hxy⟩
    have hnonneg (i : E) : 0 ≤ if f (g i).1 ≠ f (g i).2 then b i else 0 := by
      split_ifs
      · exact hb0 i
      · exact le_rfl
    by_cases hF : ∃ e ∈ F, f (g e).1 ≠ f (g e).2
    · obtain ⟨e, heF, hne⟩ := hF
      calc
        (1 : ℝ) = if f (g e).1 ≠ f (g e).2 then b e else 0 := by simp [b, heF, hne]
        _ ≤ ∑ i, if f (g i).1 ≠ f (g i).2 then b i else 0 :=
          single_le_sum (fun i _ => hnonneg i) (mem_univ e)
    · push_neg at hF
      let C := s.filter fun i => f (g i).1 ≠ f (g i).2
      have hCne : C.Nonempty := by
        by_contra hC
        rw [not_nonempty_iff_eq_empty] at hC
        apply hxy
        apply hc f _ x y
        intro e heU
        rcases mem_union.mp heU with hes | heF
        · by_contra hne
          have : e ∈ C := mem_filter.mpr ⟨hes, hne⟩
          simp [hC] at this
        · exact hF e heF
      have hCeven : Even C.card := by
        let z : V → ZMod 2 := fun v => if f v then 1 else 0
        have hz (e : E) :
            (if f (g e).1 ≠ f (g e).2 then (1 : ZMod 2) else 0) = z (g e).1 + z (g e).2 := by
          dsimp only [z]
          cases f (g e).1 <;> cases f (g e).2 <;> decide
        apply ZMod.eq_zero_iff_even.mp
        calc
          (C.card : ZMod 2) = ∑ _e ∈ C, (1 : ZMod 2) := by simp
          _ = ∑ e ∈ s, if f (g e).1 ≠ f (g e).2 then (1 : ZMod 2) else 0 := by
            rw [sum_filter]
          _ = ∑ e ∈ s, (z (g e).1 + z (g e).2) := sum_congr rfl fun e _ => hz e
          _ = 0 := he z
      have hcard : 2 ≤ C.card := by
        have hpos : 0 < C.card := card_pos.mpr hCne
        rw [Nat.even_iff] at hCeven
        omega
      calc
        (1 : ℝ) ≤ (C.card : ℝ) * (1 / 2) := by
          have h2 : (2 : ℝ) ≤ C.card := by exact_mod_cast hcard
          linarith
        _ = ∑ _i ∈ C, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ i ∈ C, if f (g i).1 ≠ f (g i).2 then b i else 0 := by
          refine sum_le_sum fun i hi => ?_
          rcases mem_filter.mp hi with ⟨his, hne⟩
          simp only [hne, ite_true, b, his]
          split_ifs <;> norm_num
        _ ≤ ∑ i, if f (g i).1 ≠ f (g i).2 then b i else 0 :=
          sum_le_univ_sum_of_nonneg hnonneg
  · have h2b : 2 * (∑ i, b i * w i) ≤ 2 * (∑ i, a i * w i) := by
      calc
        2 * (∑ i, b i * w i) = ∑ i, (2 * b i) * w i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i, ((if i ∈ s then (1 : ℝ) else 0) + 2 * (if i ∈ F then (1 : ℝ) else 0)) * w i := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hw i)
          dsimp only [b]
          split_ifs <;> norm_num
        _ = (∑ e ∈ s, w e) + 2 * (∑ e ∈ F, w e) := by
          simp only [add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib,
            ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
        _ ≤ ∑ e, 2 * a e * w e := hcost
        _ = 2 * (∑ i, a i * w i) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
    linarith

#print axioms tour_two_edges

end RailBridge
