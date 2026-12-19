import UnionCuts
import ExtremeDirection

/-!
# Rigidity from tight cuts on block unions

Finite linear blocks divide the vertex set `Σ i : I, W i`.
An extreme point is subtour feasible and has tight suffix cuts on each block.
A symmetric matrix has a zero diagonal and row sum `2` at each vertex.
This matrix is zero where the extreme point is zero, and it has the same tight suffix cuts.
It preserves the tight unions with two or more blocks on each side.
Then this matrix is equal to the extreme point.
-/

open scoped BigOperators

namespace TightChain

open Finset Filter FractionalCuts

section TightBlocks

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

private lemma eventually_add_mul_ge {a b c : ℝ} (h : c < a) :
    ∀ᶠ ε : ℝ in nhds 0, c ≤ a + ε * b := by
  have hcont : ContinuousAt (fun ε : ℝ => a + ε * b) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hlt : ∀ᶠ ε : ℝ in nhds 0, c < a + ε * b :=
    hcont.eventually (eventually_gt_nhds (by simpa using h))
  exact hlt.mono fun _ hε => hε.le

private lemma cutWeight_sub {V : Type*} [Fintype V] [DecidableEq V]
    (y x : V → V → ℝ) (U : Finset V) :
    FractionalCuts.cutWeight (y - x) U =
      FractionalCuts.cutWeight y U - FractionalCuts.cutWeight x U := by
  unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
  simp_rw [Pi.sub_apply, Finset.sum_sub_distrib]

/-- Show that `y = x` when `x` is extreme with tight suffix cuts.
The matrix `y` is symmetric with zero diagonal and row sum `2`.
It preserves the zero entries, tight suffixes and tight block unions of `x`. -/
theorem tight_union_rigid
    {x y : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : x ∈ Set.extremePoints ℝ
      {x : (Σ i, W i) → (Σ i, W i) → ℝ | FractionalCuts.SubtourFeasible x})
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (htight : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      FractionalCuts.cutWeight x (armUnion W S) = 2 →
      FractionalCuts.cutWeight y (armUnion W S) = 2)
    (hysym : ∀ u v, y u v = y v u)
    (hydiag : ∀ v, y v v = 0)
    (hyrow : ∀ v, ∑ w, y v w = 2)
    (hyzero : ∀ u v, x u v = 0 → y u v = 0)
    (hyt : ∀ i (w : W i), FractionalCuts.cutWeight y
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) :
    y = x := by
  have hxfeas : FractionalCuts.SubtourFeasible x := hx.1
  let d : (Σ i, W i) → (Σ i, W i) → ℝ := y - x
  have hlinear (ε : ℝ) (T : Finset (Σ i, W i)) :
      cutWeight (x + ε • d) T = cutWeight x T + ε * cutWeight d T :=
    cutWeight_linear x d ε T
  have hnonneg : ∀ᶠ ε : ℝ in nhds 0, ∀ u v, 0 ≤ (x + ε • d) u v := by
    rw [Filter.eventually_all]
    intro u
    rw [Filter.eventually_all]
    intro v
    rcases eq_or_lt_of_le (hxfeas.nonneg u v) with h0 | hpos
    · exact Eventually.of_forall fun ε => by
        simp [d, ← h0, hyzero u v h0.symm]
    · exact eventually_add_mul_ge hpos
  have hunion : ∀ᶠ ε : ℝ in nhds 0,
      ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
        2 ≤ FractionalCuts.cutWeight (x + ε • d) (armUnion W S) := by
    rw [Filter.eventually_all]
    intro S
    by_cases hS : 2 ≤ S.card ∧ 2 ≤ Sᶜ.card
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
      have hne : (armUnion W S).Nonempty :=
        ⟨⟨i, ⊤⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have hproper : armUnion W S ≠ univ := by
        intro he
        have hm : (⟨j, ⊤⟩ : Σ k, W k) ∈ armUnion W S := he.symm ▸ mem_univ _
        exact mem_compl.mp hj (mem_filter.mp hm).2
      rcases eq_or_lt_of_le (hxfeas.subtour (armUnion W S) hne hproper) with h2 | hgt
      · have hy2 : FractionalCuts.cutWeight y (armUnion W S) = 2 :=
          htight S hS.1 hS.2 h2.symm
        exact Eventually.of_forall fun ε _ _ => by
          have heq : FractionalCuts.cutWeight (x + ε • d) (armUnion W S) = 2 := by
            rw [hlinear, cutWeight_sub, h2.symm, hy2]
            ring
          exact heq.ge
      · exact (eventually_add_mul_ge (b := FractionalCuts.cutWeight d (armUnion W S)) hgt).mono
          fun ε hε _ _ => by
            rw [hlinear]
            exact hε
    · exact Eventually.of_forall fun _ h1 h2 => False.elim (hS ⟨h1, h2⟩)
  have hnear : ∀ᶠ ε : ℝ in nhds 0,
      x + ε • d ∈ {x : (Σ i, W i) → (Σ i, W i) → ℝ | FractionalCuts.SubtourFeasible x} := by
    filter_upwards [hnonneg, hunion] with ε hnn hu
    refine arm_union_subtourFeasible ?_ ?_ hnn ?_ ?_ hu
    · intro u v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, d]
      rw [hxfeas.symm u v, hysym u v]
    · intro v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, d]
      rw [hxfeas.diag_zero v, hydiag v]
      ring
    · intro v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, d]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hxfeas.row_sum v, hyrow v]
      ring
    · intro i w
      rw [hlinear, cutWeight_sub, ht i w, hyt i w]
      ring
  have hd : d = 0 := FractionalCuts.extreme_direction_zero hx hnear
  exact sub_eq_zero.mp hd

end TightBlocks

#print axioms tight_union_rigid

end TightChain
