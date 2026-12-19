import PetersenShort
import PetersenSplits
import RailMatchingWalk
import RailQuotient

/-!
# The threshold for three walks on a Petersen expansion

With one step on each rail, three explicit walks satisfy the budget.
Two or more steps force a matching cover of multiplicity one.
The Petersen graph has no such cover.
-/

namespace Petersen

open Finset FractionalCuts RailBridge.Subdivision

variable {n : ℕ}

theorem three_walks_iff (hn : 1 ≤ n)
    {r : RailBridge.Subdivision.City Edge n} {x}
    (hx : SubtourFeasible x) (hv : Value r rotor x) :
    WalkBudget x 1 ↔ n = 1 := by
  constructor
  · intro hw
    by_contra h
    have hc := cover_of_walk_budget (by omega) (by omega) rotor_ne rotor_three hx hv hw
    exact (by decide : ¬ Even 1) (cover_even hc)
  rintro rfl
  rw [← Short.point_eq hx hv]
  refine ⟨Short.count, Short.count_symm, Short.count_cut, ?_⟩
  intro u v
  simpa only [Nat.cast_sum, Nat.cast_one, mul_one] using Short.count_load u v

/-- The count uses ordered pairs. Each undirected edge occurs two times. -/
theorem walk_threshold (hn : 1 ≤ n) (r : RailBridge.Subdivision.City Edge n) :
    ∃ x, x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1) ∧
      Value r rotor x ∧ ¬ HasStrictCycleCuts x ∧
      (univ.filter fun e : RailBridge.Subdivision.City Edge n × RailBridge.Subdivision.City Edge n =>
        0 < x e.1 e.2).card = 2 * (15 * (n + 1) + 15) ∧
      EqualTours r x 2 ∧ WalkBudget x 2 ∧ (WalkBudget x 1 ↔ n = 1) ∧
      ∀ k, k < n → (WalkBudget x k ↔ Even k) := by
  obtain ⟨x, hx, hv⟩ := uniform_rail_point hn r rotor rotor_ne rotor_four
  have hs : 3 ≤ Fintype.card (RailBridge.Subdivision.City Edge n) := by
    simp only [Fintype.card_prod, Edge, Fintype.card_fin]
    omega
  have ho (p) : ∃ m : ℕ, Odd m ∧ (rotor ^ m) p = p :=
    ⟨3, by decide, rotor_three p⟩
  obtain ⟨hext, hhalf⟩ := rail_extreme hn hs ho hx hv
  have hbudget (k : ℕ) (he : Even k) : WalkBudget x k :=
    walk_budget_of_split (rails_cover n) (by intro i; rw [rails_length]; omega)
      rotor_ne hx hv ((split_cover_iff_even k).mpr he)
  have hnc : ¬ HasStrictCycleCuts x :=
    RailBridge.not_cycleCuts_of_simple_caps hx (fun _ _ => rails_disjoint n)
      (by intro i; rw [rails_length]; omega) hv (by simp [Edge]) rotor_ne
      (fun {p q} e => simple_core p q (Sym2.eq_iff.mp e))
  refine ⟨x, hext, hhalf, hv, hnc, ?_, Cover.tours rotor_ne rotor_four rotor_three cover_two hv
    (by decide) hn, hbudget 2 (by decide),
    three_walks_iff hn hx hv, ?_⟩
  · simpa only [Fintype.card_prod, Edge, Fintype.card_fin] using
      cap_support_count r (rails n) rotor (rails_nodup n) (fun _ _ => rails_disjoint n)
        (by intro i; rw [rails_length]; omega) hs hx hv rotor_ne
        (no_two_cycle rotor_ne rotor_three)
  intro k hk
  refine ⟨fun hw => ?_, hbudget k⟩
  by_cases hz : k = 0
  · simp [hz]
  exact cover_even (cover_of_walk_budget (by omega) hk rotor_ne rotor_three hx hv hw)

#print axioms three_walks_iff
#print axioms walk_threshold

end Petersen
