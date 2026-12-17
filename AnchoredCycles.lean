import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace DirectedGap

private theorem anchored_cycles_aux {W : Type} [Fintype W] [DecidableEq W] {I : Type} [Fintype I]
    (c : W → W → ℝ) (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (A : Set W) (g : I → W × W)
    (hspan : ∀ x : W → Bool, (∀ u ∈ A, x u = false) →
      (∀ i, x (g i).1 = x (g i).2) → ∀ u, x u = false)
    (U : Finset I) (C : Finset W) (θ : Equiv.Perm W)
    (hAC : ∀ a ∈ A, a ∈ C)
    (hfix : ∀ u, u ∉ C → θ u = u)
    (hcost : (∑ u, c u (θ u)) + ∑ i ∈ U, (c (g i).1 (g i).2 + c (g i).2 (g i).1) ≤
      ∑ i, (c (g i).1 (g i).2 + c (g i).2 (g i).1))
    (hinv : ∀ x : W → Bool, (∀ u, u ∉ A → x (θ u) = x u) →
      (∀ u, x (θ u) = x u) ∧ ∀ v ∈ C, ∃ a ∈ A, x a = x v)
    (hspent : ∀ i, i ∉ U → (g i).1 ∈ C ∧ (g i).2 ∈ C) :
    ∃ θ' : Equiv.Perm W,
      (∑ u, c u (θ' u)) ≤ ∑ i, (c (g i).1 (g i).2 + c (g i).2 (g i).1) ∧
      ∀ x : W → Bool, (∀ u, u ∉ A → x (θ' u) = x u) →
        (∀ u, x (θ' u) = x u) ∧ ∀ v, ∃ a ∈ A, x a = x v := by
  classical
  induction hn : U.card using Nat.strong_induction_on generalizing U C θ with
  | h n ih =>
    by_cases hC : ∀ w : W, w ∈ C
    · refine ⟨θ, ?_, ?_⟩
      · have hU_nonneg : 0 ≤ ∑ i ∈ U, (c (g i).1 (g i).2 + c (g i).2 (g i).1) :=
          Finset.sum_nonneg fun i _ => add_nonneg (hc _ _) (hc _ _)
        linarith
      · intro x hx
        obtain ⟨h1, h2⟩ := hinv x hx
        exact ⟨h1, fun v => h2 v (hC v)⟩
    · push_neg at hC
      obtain ⟨w₀, hw₀⟩ := hC
      let x₀ : W → Bool := fun w => decide (w ∉ C)
      have hx₀A : ∀ u ∈ A, x₀ u = false := by
        intro u huA
        simp [x₀, hAC u huA]
      have hcross_ex : ∃ i : I, x₀ (g i).1 ≠ x₀ (g i).2 := by
        by_contra hall
        push_neg at hall
        have hfalse := hspan x₀ hx₀A hall w₀
        simp [x₀, hw₀] at hfalse
      obtain ⟨i, hi_cross⟩ := hcross_ex
      have hiU : i ∈ U := by
        by_contra hiU
        obtain ⟨h1, h2⟩ := hspent i hiU
        simp [x₀, h1, h2] at hi_cross
      have huv_ex : ∃ u v : W, u ∈ C ∧ v ∉ C ∧
          (((g i).1 = u ∧ (g i).2 = v) ∨ ((g i).1 = v ∧ (g i).2 = u)) := by
        by_cases h1 : (g i).1 ∈ C
        · have h2 : (g i).2 ∉ C := by
            intro h2
            simp [x₀, h1, h2] at hi_cross
          exact ⟨(g i).1, (g i).2, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
        · have h2 : (g i).2 ∈ C := by
            by_contra h2
            simp [x₀, h1, h2] at hi_cross
          exact ⟨(g i).2, (g i).1, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨u, v, huC, hvC, huv_edge⟩ := huv_ex
      have huv : u ≠ v := fun h => hvC (h ▸ huC)
      have hvA : v ∉ A := fun hvA => hvC (hAC v hvA)
      let θ' : Equiv.Perm W := θ * Equiv.swap u v
      let C' : Finset W := insert v C
      let U' : Finset I := U.erase i
      have hAC' : ∀ a ∈ A, a ∈ C' := fun a ha => Finset.mem_insert_of_mem (hAC a ha)
      have hfix' : ∀ w, w ∉ C' → θ' w = w := by
        intro w hw
        have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v C)
        have hwC : w ∉ C := fun h => hw (Finset.mem_insert_of_mem h)
        have hwu : w ≠ u := fun h => hwC (h ▸ huC)
        have hsw : Equiv.swap u v w = w := Equiv.swap_apply_of_ne_of_ne hwu hwv
        simp [θ', hsw, hfix w hwC]
      have hedge_cost : c (g i).1 (g i).2 + c (g i).2 (g i).1 = c u v + c v u := by
        rcases huv_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]
          ring
      have hsum_diff : (∑ w : W, c w (θ' w)) - (∑ w : W, c w (θ w)) ≤ c u v + c v u := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ∑ w : W, (c w (θ' w) - c w (θ w)) =
            ∑ w ∈ ({u, v} : Finset W), (c w (θ' w) - c w (θ w)) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro w _ hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          have hsw : Equiv.swap u v w = w := Equiv.swap_apply_of_ne_of_ne hw.1 hw.2
          simp [θ', hsw]
        rw [hsub, Finset.sum_pair huv]
        have htu : θ' u = v := by simp [θ', hfix v hvC]
        have htv : θ' v = θ u := by simp [θ']
        have htri' := htri v u (θ u)
        have hvv := h0 v
        rw [htu, htv, hfix v hvC, hvv]
        linarith
      have hcost' : (∑ w, c w (θ' w)) + ∑ j ∈ U', (c (g j).1 (g j).2 + c (g j).2 (g j).1) ≤
          ∑ j, (c (g j).1 (g j).2 + c (g j).2 (g j).1) := by
        have herase : (c (g i).1 (g i).2 + c (g i).2 (g i).1) +
            ∑ j ∈ U', (c (g j).1 (g j).2 + c (g j).2 (g j).1) =
            ∑ j ∈ U, (c (g j).1 (g j).2 + c (g j).2 (g j).1) :=
          Finset.add_sum_erase U (fun j => c (g j).1 (g j).2 + c (g j).2 (g j).1) hiU
        linarith
      have hinv' : ∀ x : W → Bool, (∀ w, w ∉ A → x (θ' w) = x w) →
          (∀ w, x (θ' w) = x w) ∧ ∀ w ∈ C', ∃ a ∈ A, x a = x w := by
        intro x hx
        have hxv : x (θ u) = x v := by
          have h := hx v hvA
          simpa [θ'] using h
        have hx_old : ∀ w, w ∉ A → x (θ w) = x w := by
          intro w hwA
          by_cases hwu : w = u
          · subst hwu
            have hxu : x v = x w := by
              have h := hx w hwA
              simpa [θ', hfix v hvC] using h
            exact hxv.trans hxu
          · by_cases hwv : w = v
            · subst hwv
              rw [hfix w hvC]
            · have hsw : Equiv.swap u v w = w := Equiv.swap_apply_of_ne_of_ne hwu hwv
              have h := hx w hwA
              simpa [θ', hsw] using h
        obtain ⟨h1, h2⟩ := hinv x hx_old
        have hxvu : x v = x u := hxv.symm.trans (h1 u)
        refine ⟨?_, ?_⟩
        · intro w
          by_cases hwu : w = u
          · subst hwu
            simpa [θ', hfix v hvC] using hxvu
          · by_cases hwv : w = v
            · subst hwv
              simpa [θ'] using hxv
            · have hsw : Equiv.swap u v w = w := Equiv.swap_apply_of_ne_of_ne hwu hwv
              simpa [θ', hsw] using h1 w
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwC
          · obtain ⟨a, haA, hax⟩ := h2 u huC
            exact ⟨a, haA, hax.trans hxvu.symm⟩
          · exact h2 w hwC
      have hspent' : ∀ j, j ∉ U' → (g j).1 ∈ C' ∧ (g j).2 ∈ C' := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          rcases huv_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            exact ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_self v C⟩
          · rw [h1, h2]
            exact ⟨Finset.mem_insert_self v C, Finset.mem_insert_of_mem huC⟩
        · have hjU : j ∉ U := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
          obtain ⟨h1, h2⟩ := hspent j hjU
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
      have hlt : U'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hiU
      exact ih U'.card hlt U' C' θ' hAC' hfix' hcost' hinv' hspent' rfl

/-- The cost of all edges in the two directions bounds the cost of the permutation.
If a Boolean function is constant on each step from a point not in `A`, it is constant on each step.
Each point then has the same value as a point in `A`. -/
theorem anchored_cycles {W : Type} [Fintype W] [DecidableEq W] {I : Type} [Fintype I]
    (c : W → W → ℝ) (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (A : Set W) (g : I → W × W)
    (hspan : ∀ x : W → Bool, (∀ u ∈ A, x u = false) →
      (∀ i, x (g i).1 = x (g i).2) → ∀ u, x u = false) :
    ∃ θ : Equiv.Perm W,
      (∑ u, c u (θ u)) ≤ ∑ i, (c (g i).1 (g i).2 + c (g i).2 (g i).1) ∧
      ∀ x : W → Bool, (∀ u, u ∉ A → x (θ u) = x u) →
        (∀ u, x (θ u) = x u) ∧ ∀ v, ∃ a ∈ A, x a = x v := by
  classical
  refine anchored_cycles_aux c h0 hc htri A g hspan Finset.univ A.toFinset 1 ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact Set.mem_toFinset.mpr ha
  · intro u _
    rfl
  · simp [h0]
  · intro x _
    refine ⟨fun u => rfl, ?_⟩
    intro v hv
    exact ⟨v, Set.mem_toFinset.mp hv, rfl⟩
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

#print axioms anchored_cycles

end DirectedGap
