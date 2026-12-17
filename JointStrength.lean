import MetricPaths
import MetricCrowns
import MetricGraphs
import CliqueCertificate
import MetricCombs

/-!
# Strength of the intersection

One fractional solution satisfies all clique trees, all crowns, all
paths with k or more columns, and all graph inequalities with ten
or more groups. This includes all combs. The cost factor is the
larger of 8/7 and `1 + 1/k`.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x y : V → V → ℝ}

/-- The four classes of inequalities on the same cost table. -/
def JointFeasible (k : ℕ) (y : V → V → ℝ) : Prop :=
  TreeFeasible (fun _ _ => True) y ∧ PathsFeasible k y ∧
    Crown.Strengthened 2 y ∧ GraphTours.Strengthened 10 y

theorem JointFeasible.combs {k : ℕ} (hy : JointFeasible k y) : CombFeasible 3 y := by
  refine ⟨hy.1.1,?_⟩
  intro H G hn ho _ hd ht
  have h := hy.1.2 _ _ (comb_tree H G hn ho hd ht) trivial
  rw [card_singleton,sum_singleton,Nat.cast_one] at h
  linarith

/-- The certificate for a clique tree has weight three times the
number of teeth plus the number of handles minus one. -/
theorem trees_of_oriented {r : ℝ} (hr : 1/7 ≤ r) (hy : SubtourFeasible y)
    (hb : ∀ {I : Type} [Fintype I] {S : I → Finset V} {u : I → ℝ} {C d : V → V → ℝ},
      OrientedBound S u C d → (1+r)*(∑ i, u i) ≤ objective d y) :
    TreeFeasible (fun _ _ => True) y := by
  refine ⟨hy,?_⟩
  intro F G hc _
  obtain ⟨J,hJ,S,w,R,ho,he⟩ := hc.certificate
  have h := hb ho
  have ht : 2*(F.card : ℝ) + 1 ≤ G.card := by exact_mod_cast hc.teeth_lower
  have hl := mul_le_mul_of_nonneg_right hr (sum_nonneg (s := univ) fun i _ => ho.weights i)
  rw [he] at hl h
  unfold handleDistance at h
  rw [objective_add,objective_sum,objective_sum] at h
  simp only [objective_delta hy.symm] at h
  linarith

/-- The same choice of y works for all symmetric costs with the triangle inequality. -/
theorem joint_metric {k : ℕ} (hk : 3 ≤ k) (hx : SubtourFeasible x) :
    ∃ y, JointFeasible k y ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) → (∀ a b d, c a d ≤ c a b + c b d) →
        objective c y ≤ (1+max (1/7) (1/(k : ℝ))) * objective c x := by
  let r := max (1/7) (1/(k : ℝ))
  have hr : 1/7 ≤ r := le_max_left _ _
  have hp : 1/(k : ℝ) ≤ r := le_max_right _ _
  have hu : r ≤ 1/3 := max_le (by norm_num)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  by_cases hn : 3 ≤ Fintype.card V
  · obtain ⟨y,hy,hcost,hb⟩ := interpolated_mixture hx hn (by linarith) hu
    have h {s : ℝ} (hs : s ≤ r) {I : Type} [Fintype I]
        {S : I → Finset V} {w : I → ℝ} {C d : V → V → ℝ}
        (ho : OrientedBound S w C d) : (1+s)*(∑ i, w i) ≤ objective d y := by
      have hl := mul_le_mul_of_nonneg_left (ho.lower hx) (show 0 ≤ 1-3*r by linarith)
      have hs' := mul_le_mul_of_nonneg_right hs (sum_nonneg (s := univ) fun i _ => ho.weights i)
      linarith only [hl,hs',hb ho]
    exact ⟨y,⟨trees_of_oriented hr hy (h le_rfl),paths_of_oriented hk hy (h hp),
      Crown.of_oriented le_rfl hy (r := r) (by rw [Crown.rate_two]; linarith) (h le_rfl),
      GraphTours.of_interpolation (by decide) (by norm_num; linarith) hu hx hy hb⟩,hcost⟩
  refine ⟨x,⟨⟨hx,?_⟩,⟨hx,?_⟩,⟨hx,?_⟩,⟨hx,?_⟩⟩,?_⟩
  · intro _ _ hc _
    have := hc.order_lower
    omega
  · intro J _ hj _ _ B p z hc
    haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have := (block_sizes B hc.pieces hc.two_pieces hc.nonempty hc.columns).2.2
    omega
  · intro m hm f hf
    have hh := Fintype.card_le_of_surjective f hf
    rw [Crown.card_cells] at hh
    omega
  · intro J K _ _ _ _ hK g p f _ _ hf hsur _
    have hh := Fintype.card_le_of_surjective _ (hsur.comp hf)
    omega
  · intro c cs ct
    exact le_mul_of_one_le_left (objective_nonneg_of_entries hx (cost_nonneg cs ct))
      (le_add_of_nonneg_right (show 0 ≤ r by linarith))

#print axioms JointFeasible.combs
#print axioms joint_metric
end
end FractionalCuts
