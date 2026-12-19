import SquareAverages
import SquareEntries

/-!
# Mean edge use of the walks

After the choice of the repair, each unit edge has mean use four thirds.
Each square edge has mean use at most two thirds.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype J]
variable (L : Selection v x a) {D : J → V → Bool} {M : J → I → Bool}

private theorem half_bound {m n : ℕ} (hc : 3 * m ≤ 2 * n) :
    (3 : ℝ) * m ≤ 4 * n * (1/2) := by
  have hl : (3 : ℝ) * m ≤ 2 * n := by exact_mod_cast hc
  linarith

theorem Law.edge_bound (h : Point v x) (hw : Law v x a D M)
    (ht : ∀ i, L.r i = i → Tuned L D i) (u w : V) :
    3 * ((∑ p : J × Bool, L.walk (D p.1) (M p.1) p.2 u w : ℕ) : ℝ) ≤
      4 * Fintype.card (J × Bool) * x u w := by
  by_cases hu : 1 ≤ x u w
  · simp only [fun p : J × Bool => L.walk_unit h p.2 (D p.1) (M p.1) u w hu]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hu)
    exact_mod_cast (hw.unit_total u).le
  have hz : 0 ≤ (4 : ℝ) * Fintype.card (J × Bool) * x u w :=
    mul_nonneg (by positivity) (h.feasible.nonneg u w)
  by_cases hv : u ∈ Set.range v
  · obtain ⟨i,s,b,rfl⟩ := tip_range u hv a
    by_cases hr : w = tip v a i s (!b)
    · subst w
      simp only [L.walk_row h,(h.tip_halves a i s b).1]
      exact half_bound (hw.row_total L h ht i s)
    by_cases hc : w = tip v a i (!s) b
    · subst w
      simp only [L.walk_cross h,(h.tip_halves a i s b).2]
      exact half_bound (hw.cross_total L i b).le
    simpa [L.walk_tip h,hu,hr,hc] using hz
  simpa [fun p : J × Bool => L.walk_outside p.2 (D p.1) (M p.1) u hv w,hu] using hz

#print axioms Law.edge_bound

end
end SquareAxes
