import RailPatterns

/-!
# Expected multiplicities on two rails

Complementary contact pairs have equal mass. The mass of the four-contact
pattern is one third. Only this pattern can require a repair.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {I : Type} [Fintype I] {p : I → ℝ} {t : I → Fin 7} {q : Fin 7 → ℝ}

theorem pattern_sum (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (z : Fin 7 → ℝ) :
    ∑ i, p i * z (t i) = ∑ j, q j * z j := by
  simp_rw [← hp, sum_mul]
  rw [sum_comm (f := fun j i => (if t i = j then p i else 0) * z j)]
  simp [ite_mul]

theorem rail_budget (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h₀ : q 0 = q 1) (h₆ : q 6 = 1/3) (r : Bool) :
    (∑ i, p i * (((rail (t i) false r : ℝ) + rail (t i) true r) / 2)) ≤ 4/3 := by
  have hs : ∑ j, q j = 1 := by
    simpa [ht] using (pattern_sum hp (fun _ => 1)).symm
  have hn (j) : 0 ≤ q j := by
    rw [← hp]
    exact sum_nonneg fun i _ => by split; exact hw i; exact le_rfl
  rw [pattern_sum hp (fun j => ((rail j false r : ℝ) + rail j true r) / 2)]
  norm_num [Fin.sum_univ_succ] at hs
  cases r <;> norm_num [Fin.sum_univ_succ, rail] <;>
    linarith! [hn 2, hn 3]

theorem rung_budget (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (ht : ∑ i, p i = 1) (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₆ : q 6 = 1/3)
    (bad : I → Bool) (hz : q 0 + (∑ i, if t i = 6 ∧ bad i then p i else 0) ≤ 1/3)
    (b : Bool) :
    (∑ i, p i * (((rung (t i) (bad i) false b : ℝ) + rung (t i) (bad i) true b) / 2)) ≤
      2/3 := by
  let z := fun j => ((rung j false false b : ℝ) + rung j false true b) / 2
  have hid (j : Fin 7) (w : Bool) (a : ℝ) :
      a * (((rung j w false b : ℝ) + rung j w true b) / 2) =
        a * z j + (if j = 6 ∧ w then a else 0) := by
    fin_cases j <;> cases w <;> cases b <;> simp +decide [rung, z]
  have hs : ∑ j, q j = 1 := by
    simpa [ht] using (pattern_sum hp (fun _ => 1)).symm
  simp_rw [hid, sum_add_distrib, pattern_sum hp z]
  norm_num [Fin.sum_univ_succ] at hs
  cases b <;> norm_num [Fin.sum_univ_succ, z, rung] <;> linarith!

#print axioms rail_budget
#print axioms rung_budget

end
end RailBridge.Join.TwoRails
