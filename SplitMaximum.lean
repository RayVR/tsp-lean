import TurnIncrement
import Mathlib.Topology.Order.Compact

/-!
# Maximum fractional splitting

A compact extension polytope has a maximum total edge weight.
At a maximum, two deficient rows belong to a common tight shore.
-/

namespace FractionalCuts

open Finset Set Filter Topology
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Two minus the row sum at one vertex. -/
private def splitResidual (z : W → W → ℝ) (i : W) : ℝ := 2 - ∑ j, z i j

/-- The subtour deficit of one shore. -/
private def splitDeficit (z : W → W → ℝ) (A : Finset W) : ℝ :=
  2 * (A.card : ℝ) - crossWeight z A A

/-- Symmetric tables with row sums at most two. -/
private structure SplitPairFeasible (z : W → W → ℝ) : Prop where
  symm : ∀ i j, z i j = z j i
  diag : ∀ i, z i i = 0
  nonneg : ∀ i j, 0 ≤ z i j
  row_le : ∀ i, ∑ j, z i j ≤ 2
  shores : ∀ A : Finset W, A.Nonempty → A ≠ univ → 2 ≤ splitDeficit z A

/-- Each pair of deficient rows belongs to a common tight shore. -/
private def PairTight (z : W → W → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < splitResidual z i → 0 < splitResidual z j →
    ∃ A : Finset W, A.Nonempty ∧ A ≠ univ ∧ splitDeficit z A = 2 ∧ i ∈ A ∧ j ∈ A

private def increase (z : W → W → ℝ) (i j : W) (t : ℝ) (a b : W) : ℝ :=
  z a b + t * edgeInd i j a b

omit [Fintype W] in
private theorem crossWeight_edgeInd (i j : W) (A : Finset W) :
    crossWeight (edgeInd i j) A A = if i ∈ A ∧ j ∈ A then 2 else 0 := by
  have hone (p q : W) :
      (∑ x ∈ A, ∑ y ∈ A, if x = p ∧ y = q then (1 : ℝ) else 0) =
        if p ∈ A ∧ q ∈ A then 1 else 0 := by
    by_cases hp : p ∈ A
    · rw [sum_eq_single p]
      · by_cases hq : q ∈ A
        · rw [sum_eq_single q] <;> simp [hp, hq]
        · simp [hq, hp]
      · intro x hx hxp
        simp [hxp]
      · exact fun h ↦ (h hp).elim
    · have hz : ∀ x ∈ A, (∑ y ∈ A, if x = p ∧ y = q then (1 : ℝ) else 0) = 0 := by
        intro x hx
        have hxp : x ≠ p := fun h ↦ hp (h ▸ hx)
        simp [hxp]
      rw [if_neg (by simp [hp])]
      exact sum_eq_zero hz
  unfold crossWeight edgeInd
  simp only [sum_add_distrib]
  rw [hone i j, hone j i]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> norm_num [hi, hj]

omit [Fintype W] in
private theorem splitDeficit_increase (z : W → W → ℝ) (i j : W)
    (t : ℝ) (A : Finset W) :
    splitDeficit (increase z i j t) A = splitDeficit z A -
      if i ∈ A ∧ j ∈ A then 2 * t else 0 := by
  have hcross : crossWeight (increase z i j t) A A =
      crossWeight z A A + t * crossWeight (edgeInd i j) A A := by
    unfold crossWeight increase
    simp only [mul_add, sum_add_distrib, ← mul_sum]
  unfold splitDeficit
  rw [hcross]
  rw [crossWeight_edgeInd i j A]
  split_ifs <;> ring

private theorem split_increment {z₀ z : W → W → ℝ}
    (hz : SplitPairFeasible z) (hlower : ∀ a b, z₀ a b ≤ z a b)
    {i j : W} (hij : i ≠ j) (hi : 0 < splitResidual z i)
    (hj : 0 < splitResidual z j)
    (hloose : ∀ A : Finset W, A.Nonempty → A ≠ univ → i ∈ A → j ∈ A →
      2 < splitDeficit z A) :
    ∃ y, SplitPairFeasible y ∧ (∀ a b, z₀ a b ≤ y a b) ∧
      (∑ a, ∑ b, z a b) < ∑ a, ∑ b, y a b := by
  have hcuts : ∀ᶠ t : ℝ in nhds 0, ∀ A : Finset W, A.Nonempty → A ≠ univ →
      2 ≤ splitDeficit (increase z i j t) A := by
    rw [Filter.eventually_all]
    intro A
    by_cases hA : A.Nonempty ∧ A ≠ univ ∧ i ∈ A ∧ j ∈ A
    · have hs := hloose A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
      have hc : ContinuousAt (fun t : ℝ ↦ splitDeficit z A - 2 * t) 0 := by fun_prop
      have he : ∀ᶠ t : ℝ in nhds 0, 2 < splitDeficit z A - 2 * t :=
        hc.eventually (eventually_gt_nhds (by simpa using hs))
      filter_upwards [he] with t ht
      intro hne hp
      rw [splitDeficit_increase z i j, if_pos ⟨hA.2.2.1, hA.2.2.2⟩]
      exact ht.le
    · apply Eventually.of_forall
      intro t hne hp
      have hn : ¬ (i ∈ A ∧ j ∈ A) := fun hb ↦ hA ⟨hne, hp, hb.1, hb.2⟩
      rw [splitDeficit_increase z i j, if_neg hn, sub_zero]
      exact hz.shores A hne hp
  have he : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < t ∧ t < splitResidual z i ∧ t < splitResidual z j ∧
        ∀ A : Finset W, A.Nonempty → A ≠ univ →
          2 ≤ splitDeficit (increase z i j t) A := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hi).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hj).filter_mono nhdsWithin_le_nhds,
      hcuts.filter_mono nhdsWithin_le_nhds] with t ht hti htj hc
    exact ⟨ht, hti, htj, hc⟩
  obtain ⟨t, ht, hti, htj, htcuts⟩ := he.exists
  let y := increase z i j t
  have hrow (a : W) : ∑ b, y a b ≤ 2 := by
    simp only [y, increase, sum_add_distrib, ← mul_sum, sum_edgeInd]
    by_cases hai : a = i
    · subst a
      simp [hij]
      unfold splitResidual at hti
      linarith
    by_cases haj : a = j
    · subst a
      simp [hij, Ne.symm hij]
      unfold splitResidual at htj
      linarith
    simpa [hai, haj] using hz.row_le a
  have hysymm (a b : W) : y a b = y b a := by
    simp [y, increase, hz.symm, edgeInd_symm]
  have hydiag (a : W) : y a a = 0 := by
    simp [y, increase, hz.diag, edgeInd_diag_zero hij]
  have hynonneg (a b : W) : 0 ≤ y a b :=
    add_nonneg (hz.nonneg a b) (mul_nonneg (le_of_lt ht) (edgeInd_nonneg _ _ _ _))
  have hy : SplitPairFeasible y := ⟨hysymm, hydiag, hynonneg, hrow, htcuts⟩
  refine ⟨y, hy, ?_, ?_⟩
  · intro a b
    exact (hlower a b).trans (le_add_of_nonneg_right
      (mul_nonneg ht.le (edgeInd_nonneg _ _ _ _)))
  · simp only [y, increase, sum_add_distrib, ← mul_sum, sum_edgeInd]
    simp [hij, Ne.symm hij]
    linarith

omit [DecidableEq W] in
private theorem splitPairFeasible_mem_Icc {z : W → W → ℝ}
    (hz : SplitPairFeasible z) :
    z ∈ Set.Icc (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 2) := by
  refine ⟨hz.nonneg, fun i j ↦ ?_⟩
  exact (single_le_sum (fun k _ ↦ hz.nonneg i k) (mem_univ j)).trans (hz.row_le i)

omit [DecidableEq W] in
private theorem isClosed_splitPairFeasible :
    IsClosed {z : W → W → ℝ | SplitPairFeasible z} := by
  have hcoord (i j : W) : Continuous (fun z : W → W → ℝ ↦ z i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hrow (i : W) : Continuous (fun z : W → W → ℝ ↦ ∑ j, z i j) :=
    continuous_finset_sum _ fun j _ ↦ hcoord i j
  have hdef (A : Finset W) : Continuous (fun z : W → W → ℝ ↦ splitDeficit z A) := by
    unfold splitDeficit crossWeight
    fun_prop
  let Ssymm : Set (W → W → ℝ) := ⋂ i, ⋂ j, {z | z i j = z j i}
  let Sdiag : Set (W → W → ℝ) := ⋂ i, {z | z i i = 0}
  let Snonneg : Set (W → W → ℝ) := ⋂ i, ⋂ j, {z | 0 ≤ z i j}
  let Srow : Set (W → W → ℝ) := ⋂ i, {z | ∑ j, z i j ≤ 2}
  let Sshore : Set (W → W → ℝ) :=
    ⋂ A : Finset W, ⋂ _hne : A.Nonempty, ⋂ _hp : A ≠ univ, {z | 2 ≤ splitDeficit z A}
  have heq : {z : W → W → ℝ | SplitPairFeasible z} =
      Ssymm ∩ (Sdiag ∩ (Snonneg ∩ (Srow ∩ Sshore))) := by
    ext z
    simp only [Ssymm, Sdiag, Snonneg, Srow, Sshore, mem_inter_iff, mem_iInter,
      mem_setOf_eq]
    exact ⟨fun h ↦ ⟨h.symm, h.diag, h.nonneg, h.row_le, h.shores⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hcoord i j) (hcoord j i)).inter
    ((isClosed_iInter fun i ↦ isClosed_eq (hcoord i i) continuous_const).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hcoord i j)).inter
    ((isClosed_iInter fun i ↦ isClosed_le (hrow i) continuous_const).inter
    (isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (hdef A)))))

private theorem split_maximum_internal {z₀ : W → W → ℝ} (hz₀ : SplitPairFeasible z₀) :
    ∃ z : W → W → ℝ, SplitPairFeasible z ∧ (∀ i j, z₀ i j ≤ z i j) ∧ PairTight z := by
  let K : Set (W → W → ℝ) :=
    {z | SplitPairFeasible z ∧ ∀ i j, z₀ i j ≤ z i j}
  have hlowerClosed : IsClosed {z : W → W → ℝ | ∀ i j, z₀ i j ≤ z i j} := by
    have heq : {z : W → W → ℝ | ∀ i j, z₀ i j ≤ z i j} =
        ⋂ i, ⋂ j, {z | z₀ i j ≤ z i j} := by
      ext z
      simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le
        (continuous_const : Continuous (fun _ : W → W → ℝ ↦ z₀ i j))
        ((continuous_apply j).comp (continuous_apply i))
  have hKclosed : IsClosed K := by
    exact isClosed_splitPairFeasible.inter hlowerClosed
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed fun _ h ↦ splitPairFeasible_mem_Icc h.1
  have hKnonempty : K.Nonempty := ⟨z₀, hz₀, fun _ _ ↦ le_rfl⟩
  have hcont : Continuous (fun z : W → W → ℝ ↦ ∑ i, ∑ j, z i j) :=
    continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun j _ ↦
      (continuous_apply j).comp (continuous_apply i)
  obtain ⟨z, hzK, hmax⟩ := hKcompact.exists_isMaxOn hKnonempty hcont.continuousOn
  refine ⟨z, hzK.1, hzK.2, ?_⟩
  by_contra hp
  unfold PairTight at hp
  push_neg at hp
  obtain ⟨i, j, hij, hi, hj, hloose⟩ := hp
  have hstrict (A : Finset W) (hne : A.Nonempty) (hproper : A ≠ univ)
      (hiA : i ∈ A) (hjA : j ∈ A) : 2 < splitDeficit z A := by
    have hle := hzK.1.shores A hne hproper
    have hne' : splitDeficit z A ≠ 2 := by
      intro heq
      exact (hloose A hne hproper heq hiA) hjA
    exact lt_of_le_of_ne hle (Ne.symm hne')
  obtain ⟨y, hy, hylower, himprove⟩ := split_increment hzK.1 hzK.2 hij hi hj hstrict
  exact (not_lt_of_ge (hmax ⟨hy, hylower⟩)) himprove

/-- The maximum dominates the initial table. No pair of deficient rows permits an increase. -/
theorem split_maximum (z₀ : W → W → ℝ)
    (hs₀ : ∀ i j, z₀ i j = z₀ j i) (hd₀ : ∀ i, z₀ i i = 0)
    (hn₀ : ∀ i j, 0 ≤ z₀ i j) (hr₀ : ∀ i, ∑ j, z₀ i j ≤ 2)
    (hdef₀ : ∀ A : Finset W, A.Nonempty → A ≠ univ →
      2 ≤ 2 * (A.card : ℝ) - crossWeight z₀ A A) :
    ∃ z : W → W → ℝ,
      (∀ i j, z₀ i j ≤ z i j) ∧
      (∀ i j, z i j = z j i) ∧
      (∀ i, z i i = 0) ∧
      (∀ i j, 0 ≤ z i j) ∧
      (∀ i, ∑ j, z i j ≤ 2) ∧
      (∀ A : Finset W, A.Nonempty → A ≠ univ →
        2 ≤ 2 * (A.card : ℝ) - crossWeight z A A) ∧
      ∀ i j, i ≠ j → 0 < 2 - ∑ k, z i k → 0 < 2 - ∑ k, z j k →
        ∃ A : Finset W, A.Nonempty ∧ A ≠ univ ∧
          2 * (A.card : ℝ) - crossWeight z A A = 2 ∧ i ∈ A ∧ j ∈ A := by
  let hz₀ : SplitPairFeasible z₀ :=
    ⟨hs₀, hd₀, hn₀, hr₀, fun A hne hp ↦ hdef₀ A hne hp⟩
  obtain ⟨z, hz, hlower, hp⟩ := split_maximum_internal hz₀
  exact ⟨z, hlower, hz.symm, hz.diag, hz.nonneg, hz.row_le, hz.shores, hp⟩

#print axioms split_maximum

end
end FractionalCuts
