import SquareSwitch.Average

/-!
# Separation at every turn

Use one pair of original factors and two pairs of mixed factors.
For two different squares the choices are independent. On one square
the opposite pairs always receive different colors in a mixed row.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Squares
variable (s : Squares g I) {v : V} {a b : E} [Fintype I]

def sample (q : ℕ) (j : Fin q × Fin 3 × Finset I) : E → Bool :=
  if j.2.1 = 0 then s.first else s.mixed j.2.2

omit [Fintype I] in
theorem sample_parity (q) (j) : Parity g (s.sample q j) := by
  unfold sample
  split
  · exact s.first_parity
  exact s.mixed_parity _

theorem fair (h : s.idx a ≠ s.idx b) :
    2 * (∑ A, jump (s.mixed A a) (s.mixed A b)) = Fintype.card (Finset I) := by
  let f (A : Finset I) := jump (s.mixed A a) (s.mixed A b)
  have h₁ (A) : f A + f (A ∆ {s.idx b}) = 1 := by
    simp only [f,flip,if_neg h,if_true]
    cases s.mixed A a <;> cases s.mixed A b <;> decide
  change 2 * ∑ A, f A = _
  rw [two_mul]
  conv_lhs => rhs; rw [← sum_flips {s.idx b} f]
  rw [← sum_add_distrib]
  simp [h₁]

theorem jump_sum (ha : a ∈ star g v) (hb : b ∈ star g v) (hn : a ≠ b) :
    Fintype.card (Finset I) * jump (s.first a) (s.first b) +
      2 * (∑ A, jump (s.mixed A a) (s.mixed A b)) = 2 * Fintype.card (Finset I) := by
  rcases s.at_pair ha hb hn with h | h
  · obtain ⟨hi,hh⟩ := h
    have h₀ : s.first a = s.first b := by simp [first,hi]
    have h₁ (A) : jump (s.mixed A a) (s.mixed A b) = 1 := by
      simp only [mixed,hi]
      generalize s.bit a = x at *
      generalize s.bit b = y at *
      generalize decide (s.idx b ∈ A) = z
      cases x <;> cases y <;> cases z <;> first | contradiction | decide
    simp [h₀,h₁]
    simp [jump]
  rw [s.fair h.1]
  simp only [jump,if_neg h.2,mul_one,two_mul]

theorem quota (q : ℕ) (ha : a ∈ star g v) (hb : b ∈ star g v) (hn : a ≠ b) :
    ∑ j, jump (s.sample q j a) (s.sample q j b) = 2 * (q * Fintype.card (Finset I)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,sample,if_true,show (1 : Fin 3) ≠ 0 from by decide,
    if_false,show (2 : Fin 3) ≠ 0 from by decide,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul]
  have h := s.jump_sum ha hb hn
  rw [← mul_assoc, mul_comm 2 q,mul_assoc,← h]
  ring

variable [Fintype V] [Nonempty V]

/-- Only the two original factors and the mixed factors need the cut bound. -/
structure WideRows (s : Squares g I) : Prop where
  fixed : ∀ b, Eight g (color s.first b)
  varying : ∀ A, Eight g (s.row A)

theorem budget (hg : Quartic g) (hw : s.WideRows) (q : ℕ) (P : Finset E) :
    2 * (∑ j, ∑ b, repairRank g (color (s.sample q j) b) P) ≤
      q * Fintype.card (Finset I) * (P.card - 4) := by
  have hh := Nat.mul_le_mul_left (Fintype.card (Finset I))
    (base (connected_of_four_cuts hg.cuts) s.first hw.fixed P)
  have ha := s.both_rows hg hw.varying P
  rw [mul_left_comm] at hh
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,sample,if_true,show (1 : Fin 3) ≠ 0 from by decide,
    if_false,show (2 : Fin 3) ≠ 0 from by decide,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul]
  rw [mul_left_comm,mul_assoc q (Fintype.card (Finset I))]
  apply Nat.mul_le_mul_left
  omega

#print axioms quota
#print axioms budget

end Squares

end
end RailBridge.SquareSwitch
