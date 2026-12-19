import RailVertices
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# One tolerance for the edge probabilities of perfect matchings

An edge selects a subset of the indices. A fixed index set gives finitely many possible systems of inequalities.
For each system that has no solution, the total positive excess has a positive minimum on the simplex.
-/

namespace RailBridge.Subdivision

open Finset Set

noncomputable section

theorem uniform_matching_threshold (J : Type) [Fintype J] :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I]
        (R : Equiv.Perm (I × Bool)) (D : J → Finset I) (w : J → ℝ),
        (∀ j, Matching R (D j)) →
        (∀ j, 0 ≤ w j) →
        (∑ j, w j) = 1 →
        (∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) ≤ 1 / 3 + ε) →
        ∃ w' : J → ℝ, (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j) = 1 ∧
          ∀ i, (∑ j, w' j * if i ∈ D j then 1 else 0) = 1 / 3 := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hJ =>
      refine ⟨1, by norm_num, ?_⟩
      intro I _ _ R D w _ _ hsum _
      simp at hsum
  | inr hJ =>
      let simplex : Set (J → ℝ) :=
        (Set.univ.pi fun _ : J ↦ Set.Icc (0 : ℝ) 1) ∩ {w | ∑ j, w j = 1}
      let row : Finset J → (J → ℝ) → ℝ := fun A w ↦
        ∑ j, w j * if j ∈ A then 1 else 0
      let penalty : Finset (Finset J) → (J → ℝ) → ℝ := fun s w ↦
        ∑ A ∈ s, max 0 (row A w - 1 / 3)
      have hsimplex : IsCompact simplex := by
        have hbox : IsCompact (Set.univ.pi fun _ : J ↦ Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ ↦ isCompact_Icc
        have hclosed : IsClosed {w : J → ℝ | ∑ j, w j = 1} := by
          apply isClosed_eq
          · exact continuous_finset_sum _ fun j _ ↦ continuous_apply j
          · exact continuous_const
        exact hbox.inter_right hclosed
      have hsimplex_ne : simplex.Nonempty := by
        let j₀ : J := Classical.arbitrary J
        let w₀ : J → ℝ := fun j => if j = j₀ then 1 else 0
        refine ⟨w₀, ?_, ?_⟩
        · intro j _
          by_cases h : j = j₀ <;> simp [w₀, h]
        · simp [w₀]
      have hrow_cont (A : Finset J) : Continuous (row A) := by
        exact continuous_finset_sum _ fun j _ ↦ (continuous_apply j).mul continuous_const
      have hpenalty_cont (s : Finset (Finset J)) : Continuous (penalty s) := by
        apply continuous_finset_sum
        intro A _
        exact continuous_const.max ((hrow_cont A).sub continuous_const)
      have hpenalty_nonneg (s : Finset (Finset J)) (w : J → ℝ) :
          0 ≤ penalty s w := by
        apply sum_nonneg
        intro A _
        exact le_max_left _ _
      have local_gap (s : Finset (Finset J)) :
          ∃ δ : ℝ, 0 < δ ∧
            ((∃ w ∈ simplex, ∀ A ∈ s, row A w ≤ 1 / 3) ∨
              ∀ w ∈ simplex, (∀ A ∈ s, row A w ≤ 1 / 3 + δ) → False) := by
        by_cases hweak : ∃ w ∈ simplex, ∀ A ∈ s, row A w ≤ 1 / 3
        · exact ⟨1, by norm_num, Or.inl hweak⟩
        · obtain ⟨u, hu, hmin⟩ :=
            hsimplex.exists_isMinOn hsimplex_ne (hpenalty_cont s).continuousOn
          have hpos : 0 < penalty s u := by
            apply lt_of_le_of_ne (hpenalty_nonneg s u)
            intro hz
            apply hweak
            refine ⟨u, hu, ?_⟩
            intro A hA
            have hz' : (∑ B ∈ s, max 0 (row B u - 1 / 3)) = 0 := by
              simpa [penalty] using hz.symm
            have hterm := (sum_eq_zero_iff_of_nonneg
              (fun B _ ↦ le_max_left 0 (row B u - 1 / 3))).mp hz' A hA
            have : row A u - 1 / 3 ≤ 0 := by
              simpa [max_eq_left] using hterm
            linarith
          let δ := penalty s u / (2 * ((s.card : ℝ) + 1))
          refine ⟨δ, by dsimp [δ]; positivity, Or.inr ?_⟩
          intro w hw hbound
          have hupper : penalty s w ≤ (s.card : ℝ) * δ := by
            dsimp only [penalty]
            calc
              (∑ A ∈ s, max 0 (row A w - 1 / 3)) ≤ ∑ _A ∈ s, δ := by
                apply sum_le_sum
                intro A hA
                apply max_le
                · exact le_of_lt (by dsimp [δ]; positivity)
                · linarith [hbound A hA]
              _ = (s.card : ℝ) * δ := by simp
          have hlower := hmin hw
          change penalty s u ≤ penalty s w at hlower
          dsimp only [δ] at hupper
          have hcard : 0 ≤ (s.card : ℝ) := by positivity
          have hden : 0 < 2 * ((s.card : ℝ) + 1) := by positivity
          have hstrict :
              (s.card : ℝ) * (penalty s u / (2 * ((s.card : ℝ) + 1))) <
                penalty s u := by
            calc
              (s.card : ℝ) * (penalty s u / (2 * ((s.card : ℝ) + 1))) =
                  ((s.card : ℝ) * penalty s u) / (2 * ((s.card : ℝ) + 1)) := by ring
              _ < penalty s u := (div_lt_iff₀ hden).2 (by nlinarith)
          exact (not_lt_of_ge hlower) (lt_of_le_of_lt hupper hstrict)
      let gap : Finset (Finset J) → ℝ := fun s => (local_gap s).choose
      let values : Finset ℝ := univ.image gap
      have hvalues : values.Nonempty := by
        exact ⟨gap ∅, mem_image.mpr ⟨∅, mem_univ _, rfl⟩⟩
      let ε := values.min' hvalues
      have hεpos : 0 < ε := by
        have hmem := values.min'_mem hvalues
        obtain ⟨s, _, hs⟩ := mem_image.mp hmem
        dsimp only [ε]
        rw [← hs]
        exact (local_gap s).choose_spec.1
      refine ⟨ε, hεpos, ?_⟩
      intro I _ _ R D w hD hw hsum hbound
      let rows : Finset (Finset J) := univ.image fun i => univ.filter fun j => i ∈ D j
      have hεle : ε ≤ gap rows := by
        apply values.min'_le
        exact mem_image.mpr ⟨rows, mem_univ _, rfl⟩
      have win : w ∈ simplex := by
        refine ⟨?_, hsum⟩
        intro j _
        refine ⟨hw j, ?_⟩
        calc
          w j ≤ ∑ k, w k := single_le_sum (fun k _ ↦ hw k) (mem_univ j)
          _ = 1 := hsum
      have hrows (i : I) : univ.filter (fun j => i ∈ D j) ∈ rows :=
        mem_image.mpr ⟨i, mem_univ _, rfl⟩
      have hrow_filter (v : J → ℝ) (i : I) :
          row (univ.filter fun j => i ∈ D j) v =
            ∑ j, v j * if i ∈ D j then 1 else 0 := by
        dsimp only [row]
        apply sum_congr rfl
        intro j _
        simp
      rcases (local_gap rows).choose_spec.2 with hweak | hbad
      · obtain ⟨w', hw', hrow'⟩ := hweak
        refine ⟨w', ?_, hw'.2, ?_⟩
        · intro j
          exact (hw'.1 j (mem_univ j)).1
        · intro i
          let p : I × Bool := (i, false)
          have hu (k : I) : (∑ j, w' j * if k ∈ D j then 1 else 0) ≤ 1 / 3 := by
            have := hrow' (univ.filter fun j => k ∈ D j) (hrows k)
            rw [hrow_filter] at this
            exact this
          have htriple :
              (∑ j, w' j * if p.1 ∈ D j then 1 else 0) +
                  (∑ j, w' j * if (R p).1 ∈ D j then 1 else 0) +
                  (∑ j, w' j * if (R (R p)).1 ∈ D j then 1 else 0) = 1 := by
            calc
              _ = ∑ j, w' j * ((if p.1 ∈ D j then 1 else 0) +
                    (if (R p).1 ∈ D j then 1 else 0) +
                    (if (R (R p)).1 ∈ D j then 1 else 0)) := by
                  rw [← sum_add_distrib, ← sum_add_distrib]
                  apply sum_congr rfl
                  intro j _
                  ring
              _ = ∑ j, w' j := by
                apply sum_congr rfl
                intro j _
                have hm := hD j p
                unfold Hits at hm
                by_cases h₁ : p.1 ∈ D j <;>
                  by_cases h₂ : (R p).1 ∈ D j <;>
                    by_cases h₃ : (R (R p)).1 ∈ D j <;>
                      simp [h₁, h₂, h₃] at hm ⊢
              _ = 1 := hw'.2
          dsimp [p] at htriple
          linarith [hu i, hu (R p).1, hu (R (R p)).1]
      · exfalso
        apply hbad w win
        intro A hA
        obtain ⟨i, _, rfl⟩ := mem_image.mp hA
        have hi := hbound i
        dsimp only [gap] at hεle
        change row (univ.filter fun j => i ∈ D j) w ≤ 1 / 3 + (local_gap rows).choose
        rw [hrow_filter]
        exact hi.trans (add_le_add_left hεle (1 / 3))

#print axioms uniform_matching_threshold

end

end RailBridge.Subdivision
