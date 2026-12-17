import FractionalCuts
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

open scoped BigOperators

namespace FractionalCuts

private lemma subtourFeasible_entry_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : SubtourFeasible y) (u v : V) :
    y u v ∈ Set.Icc (0 : ℝ) 2 := by
  refine ⟨hy.nonneg u v, ?_⟩
  calc
    y u v ≤ ∑ w : V, y u w :=
      Finset.single_le_sum (fun w _ => hy.nonneg u w) (Finset.mem_univ v)
    _ = 2 := hy.row_sum u

private lemma continuous_entry {V : Type*} (u v : V) :
    Continuous (fun y : V → V → ℝ => y u v) :=
  (continuous_apply v).comp (continuous_apply u)

private lemma continuous_cutWeight {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Continuous (fun y : V → V → ℝ => cutWeight y U) := by
  unfold cutWeight crossWeight
  exact continuous_finset_sum U fun u _ =>
    continuous_finset_sum Uᶜ fun v _ => continuous_entry u v

private lemma continuous_objective {V : Type*} [Fintype V] (c : V → V → ℝ) :
    Continuous (fun y : V → V → ℝ => objective c y) := by
  unfold objective
  exact continuous_const.mul <|
    continuous_finset_sum Finset.univ fun u _ =>
      continuous_finset_sum Finset.univ fun v _ =>
        continuous_const.mul (continuous_entry u v)

private lemma continuous_sqSum {V : Type*} [Fintype V] :
    Continuous (fun y : V → V → ℝ => ∑ u : V, ∑ v : V, (y u v) ^ 2) :=
  continuous_finset_sum Finset.univ fun u _ =>
    continuous_finset_sum Finset.univ fun v _ =>
      (continuous_entry u v).pow 2

private lemma isClosed_subtourFeasible {V : Type*} [Fintype V] [DecidableEq V] :
    IsClosed {y : V → V → ℝ | SubtourFeasible y} := by
  have hEq : {y : V → V → ℝ | SubtourFeasible y} =
      (⋂ u, ⋂ v, {y | y u v = y v u}) ∩
      (⋂ v, {y | y v v = 0}) ∩
      (⋂ u, ⋂ v, {y | 0 ≤ y u v}) ∩
      (⋂ v, {y | degree y v = 2}) ∩
      (⋂ U : Finset V, ⋂ _ : U.Nonempty, ⋂ _ : U ≠ Finset.univ, {y | 2 ≤ cutWeight y U}) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hy
      exact ⟨⟨⟨⟨hy.symm, hy.diag_zero⟩, hy.nonneg⟩, hy.degree_two⟩, hy.subtour⟩
    · rintro ⟨⟨⟨⟨hsym, hdiag⟩, hnonneg⟩, hdeg⟩, hsub⟩
      exact ⟨hsym, hdiag, hnonneg, hdeg, hsub⟩
  rw [hEq]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq (continuous_entry u v) (continuous_entry v u)
  · exact isClosed_iInter fun v => isClosed_eq (continuous_entry v v) continuous_const
  · exact isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_le continuous_const (continuous_entry u v)
  · exact isClosed_iInter fun v => isClosed_eq (continuous_cutWeight {v}) continuous_const
  · exact isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_cutWeight U)

private lemma isCompact_subtourFeasible {V : Type*} [Fintype V] [DecidableEq V] :
    IsCompact {y : V → V → ℝ | SubtourFeasible y} := by
  have hBox : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hBox.of_isClosed_subset isClosed_subtourFeasible ?_
  intro y hy u _ v _
  exact subtourFeasible_entry_mem_Icc hy u v

private lemma objective_add_eq_two_mul {V : Type*} [Fintype V] (c a b y : V → V → ℝ)
    (hab : ∀ u v, a u v + b u v = 2 * y u v) :
    objective c a + objective c b = 2 * objective c y := by
  unfold objective
  have hsum :
      (∑ u : V, ∑ v : V, c u v * a u v) + (∑ u : V, ∑ v : V, c u v * b u v) =
        2 * ∑ u : V, ∑ v : V, c u v * y u v := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h := hab u v
    calc
      c u v * a u v + c u v * b u v = c u v * (a u v + b u v) := by ring
      _ = c u v * (2 * y u v) := by rw [h]
      _ = 2 * (c u v * y u v) := by ring
  linarith

/-- Each feasible point gives a feasible LP vertex.
The objective value of this LP vertex is less than or equal to the initial value. -/
theorem exists_subtour_vertex {V : Type} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    ∃ y : V → V → ℝ, SubtourFeasible y ∧ objective c y ≤ objective c x ∧
      ∀ a b : V → V → ℝ, SubtourFeasible a → SubtourFeasible b →
        (∀ u v, a u v + b u v = 2 * y u v) → a = b := by
  let S : Set (V → V → ℝ) := {z | SubtourFeasible z}
  have hScomp : IsCompact S := isCompact_subtourFeasible
  have hSne : S.Nonempty := ⟨x, hx⟩
  obtain ⟨y₀, hy₀S, hy₀min⟩ := hScomp.exists_isMinOn hSne (continuous_objective c).continuousOn
  let m : ℝ := objective c y₀
  let F : Set (V → V → ℝ) := S ∩ {z | objective c z = m}
  have hFclosed : IsClosed F :=
    isClosed_subtourFeasible.inter (isClosed_eq (continuous_objective c) continuous_const)
  have hFcomp : IsCompact F := hScomp.of_isClosed_subset hFclosed Set.inter_subset_left
  have hFne : F.Nonempty := ⟨y₀, hy₀S, rfl⟩
  let sqSum : (V → V → ℝ) → ℝ := fun z => ∑ u : V, ∑ v : V, (z u v) ^ 2
  obtain ⟨y, hyF, hymax⟩ := hFcomp.exists_isMaxOn hFne continuous_sqSum.continuousOn
  have hy_eq : objective c y = m := hyF.2
  refine ⟨y, hyF.1, ?_, ?_⟩
  · have hle : m ≤ objective c x := hy₀min hx
    linarith
  · intro a b ha hb hab
    have hmin_a : m ≤ objective c a := hy₀min ha
    have hmin_b : m ≤ objective c b := hy₀min hb
    have hlin : objective c a + objective c b = 2 * objective c y :=
      objective_add_eq_two_mul c a b y hab
    have haF : a ∈ F := ⟨ha, show objective c a = m by linarith⟩
    have hbF : b ∈ F := ⟨hb, show objective c b = m by linarith⟩
    have hsq_a : sqSum a ≤ sqSum y := hymax haF
    have hsq_b : sqSum b ≤ sqSum y := hymax hbF
    have hpar :
        (∑ u : V, ∑ v : V, (a u v - b u v) ^ 2) =
          2 * sqSum a + 2 * sqSum b - 4 * sqSum y := by
      dsimp only [sqSum]
      have hterm : ∀ u v : V,
          (a u v - b u v) ^ 2 = 2 * (a u v) ^ 2 + 2 * (b u v) ^ 2 - 4 * (y u v) ^ 2 := by
        intro u v
        have h : 4 * (y u v) ^ 2 = (a u v + b u v) ^ 2 := by
          rw [hab u v]
          ring
        rw [h]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_nonneg : 0 ≤ ∑ u : V, ∑ v : V, (a u v - b u v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    have hsum_zero : (∑ u : V, ∑ v : V, (a u v - b u v) ^ 2) = 0 := by linarith
    funext u v
    have hrow : (∑ w : V, (a u w - b u w) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
        Finset.sum_nonneg fun w _ => sq_nonneg _).mp hsum_zero u (Finset.mem_univ u)
    have hentry : (a u v - b u v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg _).mp hrow v (Finset.mem_univ v)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hentry)

#print axioms exists_subtour_vertex

end FractionalCuts
