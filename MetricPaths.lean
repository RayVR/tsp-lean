import OrientedMix
import PathSpacing
import MetricCliqueTrees

/-!
# The metric bound for all path configurations

The cost factor for k or more columns is `1 + 1/k`.
The same solution satisfies all the inequalities.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem path_base_ge (p : I → ℕ) : (Fintype.card I : ℝ) ≤ pathBase p := by
  have he : (Fintype.card I : ℝ) = ∑ _ : I, (1:ℝ) := by simp
  rw [he]
  exact sum_le_sum fun _ _ => le_add_of_nonneg_right (by positivity)

/-- A solution that amplifies each oriented bound by the required factor
satisfies all path inequalities for k or more columns. -/
theorem paths_of_oriented {k : ℕ} (hk : 3 ≤ k) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (h : ∀ {J : Type} [Fintype J] {S : J → Finset V} {w : J → ℝ} {R d : V → V → ℝ},
       OrientedBound S w R d → (1 + 1/(k : ℝ)) * (∑ j, w j) ≤ objective d x) :
    PathsFeasible k x := by
  refine ⟨hx,?_⟩
  intro J _ hn _ hj B p z hc
  haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S,w,ho,he⟩ := hc.certificate
  have hc' := h ho
  rw [he] at hc'
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (k : ℝ) ≤ pathBase p := (Nat.cast_le.mpr hj).trans (path_base_ge p)
  have hi := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1/(k : ℝ) by positivity)
  rw [one_div_mul_cancel hk'.ne'] at hi
  linarith

theorem metric_paths {k : ℕ} (hk : 3 ≤ k)
    {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (hx : SubtourFeasible x) :
    ∃ y, PathsFeasible k y ∧ objective c y ≤ (1 + 1/(k : ℝ)) * objective c x := by
  have hr : 1/(k : ℝ) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨y,hy,hcost,hb⟩ := oriented_mixture hx hn (by positivity) hr
    exact ⟨y,paths_of_oriented hk hy hb,hcost c cs ct⟩
  · refine ⟨x,⟨hx,?_⟩,le_mul_of_one_le_left
      (objective_nonneg_of_entries hx (cost_nonneg cs ct)) (le_add_of_nonneg_right (by positivity))⟩
    intro J _ hj _ _ B p z hc
    haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have := (block_sizes B hc.pieces hc.two_pieces hc.nonempty hc.columns).2.2
    omega

#print axioms metric_paths
end
end FractionalCuts
