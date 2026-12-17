import TwistTable

/-!
# A violation with denominator three

The five rows use the upper pentagon and four sets
of four vertices each. The right side before division is 98.
The rounded objective exceeds 32 by one ninth.
-/

namespace TwistedPrism
open Finset FractionalCuts HalfCuts
noncomputable section

def group (a : Fin 18) : Fin 6 :=
  ⟨3 * (a.val / 9) + (a.val % 9 + 3) / 4, by omega⟩

def sets : List (Finset (Fin 18)) :=
  (univ.filter fun a : Fin 18 => a.val < 9) ::
    ([1,2,4,5] : List (Fin 6)).map (fun i => univ.filter fun a => group a = i)

def height (a : Fin 18) : ℕ := ![2,3,1,4,0,1,5,0,3,2] (node a)

def roundedCost (a b : Fin 18) : ℕ := coeff sets height 0 a b / 3

theorem proper : ∀ S ∈ sets, large S := by
  have h : sets.all (fun S => decide (2 ≤ S.card ∧ S.card ≤ 16)) = true := by
    decide +kernel
  intro S hS
  have hh := of_decide_eq_true (List.all_eq_true.mp h S hS)
  exact ⟨hh.1,by rw [card_compl,Fintype.card_fin]; omega⟩

theorem value : objective (fun a b => (roundedCost a b : ℝ)) point = 289/9 := by
  have h : (∑ a, ∑ b, roundedCost a b * units (node a) (node b)) = 2312 := by
    decide +kernel
  simp only [objective,point,← mul_div_assoc,← sum_div,← Nat.cast_mul,← Nat.cast_sum,h]
  norm_num

theorem fails_thirds : ¬ Denominator 3 point := by
  intro h
  have hb := h sets height 0 proper
  have hrow : rhs sets height 0 = 98 := by decide +kernel
  rw [hrow] at hb
  change objective (fun a b => (roundedCost a b : ℝ)) point ≤ ((98/3 : ℕ) : ℝ) at hb
  norm_num [value] at hb

theorem fails_first : ¬ FirstClosure point := fun h => fails_thirds (h.denominator (by decide))

#print axioms value
#print axioms fails_thirds
#print axioms fails_first
end
end TwistedPrism
