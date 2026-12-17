import GraphCertificate
import InterpolatedBounds
import MetricCliqueTrees

/-!
# Metric graph inequalities

Let h be the number of labels and m the number of nonempty groups.
Each graph triangle must have a single group. Interpolation gives a
lower bound of h + r m for the graph price. If the graph has no
Hamiltonian cycle, the graph inequality requires h + 1.
-/

namespace GraphTours
open Finset FractionalCuts TSPRealTours SelectedCutTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Add a graph inequality for each graph with the specified minimum
number of groups. -/
def Strengthened (m : ℕ) (y : V → V → ℝ) : Prop :=
  SubtourFeasible y ∧
    ∀ {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K],
    m ≤ Fintype.card K →
    ∀ (g : J → J → Bool) (p : J → K) (f : V → J),
    (∀ a b, g a b = g b a) →
    (∀ r l, IsTour r l → ∃ e ∈ arcs r l r, g e.1 e.2 = false) →
    Function.Surjective f → Function.Surjective p → Groups g p →
    (Fintype.card J : ℝ) + 1 ≤ objective (fun a b => edgePrice g (f a) (f b)) y

theorem of_interpolation {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 1/(m : ℝ) ≤ r)
    (hu : r ≤ 1/3) {x y : V → V → ℝ} (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (hb : ∀ {I : Type} [Fintype I] {A : I → Finset V} {u : I → ℝ}
        {C d : V → V → ℝ}, OrientedBound A u C d →
        (1-3*r)*objective d x + 4*r*(∑ i, u i) ≤ objective d y) :
    Strengthened m y := by
  refine ⟨hy,?_⟩
  intro J K _ _ _ _ hK g p f _ _ hf hp hg
  have hc := (hm.trans hK).trans (Fintype.card_le_of_surjective _ hp)
  haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S,w,ho,he⟩ := hg.certificate hf hp (hm.trans hK)
  have hb' := hb ho
  rw [he] at hb'
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  have hk : 1 ≤ r*(Fintype.card K : ℝ) :=
    ((div_le_iff₀ hm').mp hr).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) hr')
  have hl := mul_le_mul_of_nonneg_left (price_lower g hf hx) (show 0 ≤ 1-3*r by linarith)
  linarith only [hl,hb',hk]

theorem metric_graphs {m : ℕ} (hm : 3 ≤ m)
    {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a) (ct : ∀ a b d, c a d ≤ c a b + c b d)
    (hx : SubtourFeasible x) :
    ∃ y, Strengthened m y ∧ objective c y ≤ (1+1/(m : ℝ)) * objective c x := by
  have hu : 1/(m : ℝ) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨y,hy,hcost,hb⟩ := interpolated_mixture hx hn (by positivity) hu
    exact ⟨y,of_interpolation hm le_rfl hu hx hy hb,hcost c cs ct⟩
  · refine ⟨x,⟨hx,?_⟩,le_mul_of_one_le_left
      (objective_nonneg_of_entries hx (cost_nonneg cs ct)) (le_add_of_nonneg_right (by positivity))⟩
    intro J K _ _ _ _ hK g p f _ _ hf hp _
    exact (hn ((hm.trans hK).trans (Fintype.card_le_of_surjective _ (hp.comp hf)))).elim

/-- A triangle-free graph permits one group for each vertex. -/
theorem of_triangle_free {J : Type} {g : J → J → Bool}
    (hf : ∀ v a b, g v a = true → g v b = true → g a b = false) : Groups g id := by
  intro v a b hva hvb hab
  rw [hf v a b hva hvb] at hab
  contradiction

#print axioms metric_graphs
end
end GraphTours
