import CliqueLoss
import ColoredVertex

/-!
# Strength of clique trees for symmetric metric costs

The same solution satisfies all selected clique trees. Use the numbers of handles and teeth to select the trees.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Add the clique tree inequalities if the two sizes satisfy P. -/
def TreeFeasible (P : ℕ → ℕ → Prop) (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧ ∀ F G, CliqueTree F G → P F.card G.card →
    3 * (G.card : ℝ) + 2 * F.card - 1 ≤
      (∑ H ∈ F, cutWeight x H) + ∑ A ∈ G, cutWeight x A

omit [Fintype V] [DecidableEq V] in
/-- A symmetric cost that satisfies the triangle inequality is nonnegative. -/
theorem cost_nonneg {c : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (a b : V) : 0 ≤ c a b := by
  linarith [ct a b a, ct a a a, cs a b]

/-- A factor valid for each selected size works for their intersection. -/
theorem metric_trees {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/7)
    {P : ℕ → ℕ → Prop}
    (hp : ∀ h t : ℕ, 1 ≤ h → 2*h+1 ≤ t → P h t →
      (h : ℝ) ≤ r * (3 * (t : ℝ) + h - 1))
    {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (hx : SubtourFeasible x) :
    ∃ y, TreeFeasible P y ∧ objective c y ≤ (1+r) * objective c x := by
  by_cases hn : 4 ≤ Fintype.card V
  · obtain ⟨z,hz,hcost,f,hf⟩ := colored_vertex hx c
    obtain ⟨T,h⟩ := full_turns hz hn f hf
    refine ⟨mix z T r,⟨h.mix_feasible hz hr (by linarith),?_⟩,
      (h.mix_cost hr c cs ct).trans (mul_le_mul_of_nonneg_left hcost (by positivity))⟩
    intro F G hc hsize
    refine le_trans ?_ (h.mix_clique hz hr hu hc)
    linarith [hp _ _ (card_pos.mpr hc.handles) hc.teeth_lower hsize]
  · refine ⟨x,⟨hx,fun _ _ hc _ => (hn hc.order_lower).elim⟩,
      le_mul_of_one_le_left (objective_nonneg_of_entries hx (cost_nonneg cs ct))
        (le_add_of_nonneg_right hr)⟩

/-- All clique trees together have a cost factor of at most eight sevenths. -/
theorem metric_cliques {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (hx : SubtourFeasible x) :
    ∃ y, TreeFeasible (fun _ _ => True) y ∧ objective c y ≤ 8/7 * objective c x := by
  rw [show (8:ℝ)/7 = 1+1/7 by norm_num]
  refine metric_trees (by norm_num) le_rfl ?_ cs ct hx
  intro h t _ ht _
  have : 2*(h : ℝ)+1 ≤ t := by exact_mod_cast ht
  linarith

/-- With at most m handles, the cost factor decreases to (8m+2)/(7m+2). -/
theorem metric_cliques_bounded (m : ℕ)
    {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (hx : SubtourFeasible x) :
    ∃ y, TreeFeasible (fun h _ => h ≤ m) y ∧
      objective c y ≤ (1 + (m : ℝ) / (7*m+2)) * objective c x := by
  refine metric_trees (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) ?_ cs ct hx
  intro h t _ ht hm
  have ht' : 2*(h : ℝ)+1 ≤ t := by exact_mod_cast ht
  have hm' : (h : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) m)]

#print axioms metric_trees
#print axioms metric_cliques
#print axioms metric_cliques_bounded
end
end FractionalCuts
