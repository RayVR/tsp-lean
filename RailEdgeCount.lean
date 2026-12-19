import CapSupport

/-!
# Edge weights on a uniform rail expansion
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n} {x : City I n → City I n → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem no_two_cycle (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) : R (R p) ≠ p := by
  intro h
  have hp := congrArg R h
  rw [htri p] at hp
  exact hR p (congrArg Prod.fst hp)

theorem port_arc_half (hn : 1 ≤ n) (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p) (p : I × Bool) :
    x (tip n p) (tip n (R p)) = 1 / 2 := by
  simpa only [portCity_rails] using cap_half r (rails n) (rails_nodup n)
    (fun _ _ => rails_disjoint n) (by intro i; rw [rails_length]; omega) hx hv hR hsep p

/-- Two cities on one rail can have positive weight only on a unit step. -/
theorem rail_neighbor (hx : SubtourFeasible x) (hv : Value r R x)
    (hR : ∀ p, p.1 ≠ (R p).1) {i : I} {a b : Fin (n + 1)}
    (h : 0 < x (i, a) (i, b)) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  by_contra! he
  have hv' := hv _ (edgeInd_symm (i, a) (i, b))
  rw [CutObjectives.objective_edge_value hx.symm] at hv'
  have hl (j : I) : line (edgeInd (i, a) (i, b)) (rails n j) = 0 := by
    rw [rails, line_ofFn]
    apply sum_eq_zero
    intro s _
    have ha : ¬ (s.castSucc = a ∧ s.succ = b) := by
      rintro ⟨rfl, rfl⟩
      exact he.1 rfl
    have hb : ¬ (s.castSucc = b ∧ s.succ = a) := by
      rintro ⟨rfl, rfl⟩
      exact he.2 rfl
    by_cases e : j = i <;> simp [edgeInd, e, ha, hb]
  have hp (p : I × Bool) : edgeInd (i, a) (i, b) (tip n p) (tip n (R p)) = 0 := by
    by_cases e : p.1 = i
    · subst i
      simp [edgeInd, tip, (hR p).symm]
    · simp [edgeInd, tip, e]
  simp only [hl, sum_const_zero, portSum, portCity_rails, hp, zero_div, zero_add] at hv'
  exact h.ne' hv'

#print axioms port_arc_half

end
end RailBridge.Subdivision
