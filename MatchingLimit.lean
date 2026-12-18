import RailVertices
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace RailBridge.Subdivision

open Finset Set

noncomputable section

theorem matching_limit {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (R : Equiv.Perm (I × Bool))
    (h : ∀ ε : ℝ, 0 < ε → ∃ (D : J → Finset I) (w : J → ℝ),
      (∀ j, Matching R (D j)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) ≤ 1 / 3 + ε) :
    ∃ (D : J → Finset I) (w : J → ℝ),
      (∀ j, Matching R (D j)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) = 1 / 3 := by
  classical
  let valid := fun D : J → Finset I ↦ ∀ j, Matching R (D j)
  let configs : Finset (J → Finset I) := univ.filter valid
  let simplex : Set (J → ℝ) :=
    (Set.univ.pi fun _ : J ↦ Set.Icc (0 : ℝ) 1) ∩ {w | ∑ j, w j = 1}
  let marginal := fun (D : J → Finset I) (w : J → ℝ) (i : I) ↦
    ∑ j, w j * if i ∈ D j then 1 else 0
  let M : Set (I → ℝ) := ⋃ D ∈ configs, marginal D '' simplex
  let x₀ : I → ℝ := fun _ ↦ 1 / 3
  have hsimplex : IsCompact simplex := by
    have hbox : IsCompact (Set.univ.pi fun _ : J ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed {w : J → ℝ | ∑ j, w j = 1} := by
      apply isClosed_eq
      · exact continuous_finset_sum _ fun j _ ↦ continuous_apply j
      · exact continuous_const
    exact hbox.inter_right hclosed
  have hmarginal (D : J → Finset I) : Continuous (marginal D) := by
    apply continuous_pi
    intro i
    exact continuous_finset_sum _ fun j _ ↦
      (continuous_apply j).mul continuous_const
  have hMcompact : IsCompact M := by
    exact configs.isCompact_biUnion fun D _ ↦ hsimplex.image (hmarginal D)
  have in_simplex {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) :
      w ∈ simplex := by
    refine ⟨?_, hsum⟩
    intro j _
    refine ⟨hw j, ?_⟩
    calc
      w j ≤ ∑ k, w k := by
        apply Finset.single_le_sum (fun k _ ↦ hw k) (mem_univ j)
      _ = 1 := hsum
  have hMne : M.Nonempty := by
    obtain ⟨D, w, hD, hw, hsum, _⟩ := h 1 (by norm_num)
    refine ⟨marginal D w, ?_⟩
    refine mem_iUnion₂.mpr ⟨D, mem_filter.mpr ⟨mem_univ _, hD⟩, ?_⟩
    exact ⟨w, in_simplex hw hsum, rfl⟩
  have approximate (ε : ℝ) (hε : 0 < ε) : ∃ y ∈ M, dist y x₀ ≤ 2 * ε := by
    obtain ⟨D, w, hD, hw, hsum, hu⟩ := h ε hε
    refine ⟨marginal D w, ?_, ?_⟩
    · refine mem_iUnion₂.mpr ⟨D, mem_filter.mpr ⟨mem_univ _, hD⟩, ?_⟩
      exact ⟨w, in_simplex hw hsum, rfl⟩
    · rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      apply abs_le.mpr
      constructor
      · let p : I × Bool := (i, false)
        have htri : marginal D w p.1 + marginal D w (R p).1 +
            marginal D w (R (R p)).1 = 1 := by
          dsimp only [marginal]
          calc
            (∑ j, w j * if p.1 ∈ D j then 1 else 0) +
                  (∑ j, w j * if (R p).1 ∈ D j then 1 else 0) +
                  (∑ j, w j * if (R (R p)).1 ∈ D j then 1 else 0) =
                ∑ j, w j * ((if p.1 ∈ D j then 1 else 0) +
                  (if (R p).1 ∈ D j then 1 else 0) +
                  (if (R (R p)).1 ∈ D j then 1 else 0)) := by
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl
                    intro j _
                    ring
            _ = ∑ j, w j := by
              apply Finset.sum_congr rfl
              intro j _
              have hm := hD j p
              unfold Hits at hm
              by_cases h₁ : p.1 ∈ D j <;>
                by_cases h₂ : (R p).1 ∈ D j <;>
                  by_cases h₃ : (R (R p)).1 ∈ D j <;>
                    simp [h₁, h₂, h₃] at hm ⊢
            _ = 1 := hsum
        have h₁ := hu (R p).1
        have h₂ := hu (R (R p)).1
        dsimp [p] at htri
        change -(2 * ε) ≤ marginal D w i - 1 / 3
        linarith
      · change marginal D w i - 1 / 3 ≤ 2 * ε
        linarith [hu i]
  have hdist : Continuous fun y : I → ℝ ↦ dist y x₀ :=
    continuous_dist.comp₂ continuous_id continuous_const
  obtain ⟨y, hy, hymin⟩ := hMcompact.exists_isMinOn hMne hdist.continuousOn
  have hyzero : dist y x₀ = 0 := by
    by_contra hne
    have hpos : 0 < dist y x₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    obtain ⟨z, hz, hclose⟩ := approximate (dist y x₀ / 4) (by positivity)
    have hmin := hymin hz
    change dist y x₀ ≤ dist z x₀ at hmin
    linarith
  have hyx : y = x₀ := dist_eq_zero.mp hyzero
  rw [hyx] at hy
  obtain ⟨D, hDc, w, hw, heq⟩ := mem_iUnion₂.mp hy
  have hD : valid D := (mem_filter.mp hDc).2
  refine ⟨D, w, hD, ?_, hw.2, ?_⟩
  · intro j
    exact (hw.1 j (mem_univ j)).1
  · intro i
    simpa [marginal, x₀] using congrFun heq i

#print axioms RailBridge.Subdivision.matching_limit

end

end RailBridge.Subdivision
