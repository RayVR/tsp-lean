import MetricPaths
import RegularConfiguration
import RegularPrice
import RegularCuts

/-!
# Sharp limits for the path inequalities

Use k columns of p unit steps. The price of a change of column is two
steps. The fractional optimum is k times the price of p+2 steps.
A single path inequality adds one full unit of height to this bound.
-/

namespace RegularPaths
open Finset FractionalCuts
noncomputable section

variable {k p : ℕ}

theorem regular_base (k p : ℕ) :
    pathBase (fun _ : Fin k => p) = (k : ℝ) * (1 + 2/(p : ℝ)) := by
  simp [pathBase,mul_add]

/-- The equal-column metric attains the dual cut bound. -/
theorem point_optimal (hk : 3 ≤ k) (hp : 1 ≤ p) :
    IsLPOptimum (price (k := k) (p := p)) point ∧
    objective (price (k := k) (p := p)) point = (k : ℝ) * (1 + 2/(p : ℝ)) := by
  have hk' : 2 ≤ k := by omega
  have hx := regular_feasible hk' hp
  have he := point_price hp hx (row_total hk')
  haveI : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨B,z,h,hd⟩ := as_path (k := k) hp
  obtain ⟨S,u,ho,hu⟩ := h.certificate
  refine ⟨⟨hx,?_⟩,he⟩
  intro y hy
  have hn : 3 ≤ Fintype.card (City k p) := by
    simp [City]
    nlinarith
  obtain ⟨T,ht,hb⟩ := balanced_turns hy hn
  have h0 := ho.mix_lower hy ht hb (r := 0) le_rfl (by norm_num)
  rw [he,hd]
  rw [show mix y T 0 = y by funext a b; simp [mix]] at h0
  simpa [hu,regular_base] using h0

/-- One inequality in the selected class forces one more unit. -/
theorem regular_lower (hk : 3 ≤ k) (ho : Odd k) (hp : 1 ≤ p)
    {y : City k p → City k p → ℝ} (hy : PathsFeasible k y) :
    1 + (k : ℝ) * (1 + 2/(p : ℝ)) ≤ objective price y := by
  obtain ⟨B,z,h,hd⟩ := as_path (k := k) hp
  rw [hd,← regular_base]
  exact hy.2 (by simpa using hk) (by simpa using ho) (by simp) _ _ _ h

/-- For each odd k of three or more, the factor `1 + 1/k` is sharp. -/
theorem paths_approach (hk : 3 ≤ k) (ho : Odd k) {r : ℝ}
    (hr : r < 1 + 1/(k : ℝ)) :
    ∃ p : ℕ, 1 ≤ p ∧ IsLPOptimum (price (k := k) (p := p)) point ∧
      ∀ y : City k p → City k p → ℝ, PathsFeasible k y →
        r * objective (price (k := k) (p := p)) point < objective price y := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < 1 - (r-1)*k := by
    have := (lt_div_iff₀ hk').mp (show r-1 < 1/(k : ℝ) by linarith)
    linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (2 * (r-1) * k / (1 - (r-1)*k))
  let p := q+1
  have hp : 1 ≤ p := by omega
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨hopt,hval⟩ := point_optimal hk hp
  refine ⟨p,hp,hopt,fun y hy => ?_⟩
  rw [hval]
  apply lt_of_lt_of_le _ (regular_lower hk ho hp hy)
  have ht := (div_lt_iff₀ hs).mp (hq.trans_le (show (q : ℝ) ≤ p by exact_mod_cast Nat.le_succ q))
  field_simp
  rw [div_lt_div_iff_of_pos_right hp']
  linarith

#print axioms point_optimal
#print axioms paths_approach
end
end RegularPaths
