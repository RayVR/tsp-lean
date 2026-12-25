import RailWalkBudget

/-!
# Exact walk budgets

One member takes the remaining integral edge counts.
The even degrees of the full budget preserve all cut parities.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

noncomputable section

private theorem internal_even {V : Type} [Fintype V] [DecidableEq V]
    (m : V → V → ℕ) (hs : ∀ u v, m u v = m v u) (hd : ∀ u, m u u = 0)
    (S : Finset V) : Even (∑ u ∈ S, ∑ v ∈ S, m u v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
      have hrev : (∑ v ∈ S, m v u) = ∑ v ∈ S, m u v := by
        apply sum_congr rfl
        intro v _
        exact hs v u
      simp only [sum_insert hu, hd, zero_add]
      rw [sum_add_distrib, hrev]
      rw [Nat.even_add, Nat.even_add]
      tauto

/-- A symmetric table with even degrees and no loops has even cut sizes. -/
theorem railCut_even {V : Type} [Fintype V] [DecidableEq V]
    (m : V → V → ℕ) (hs : ∀ u v, m u v = m v u) (hd : ∀ u, m u u = 0)
    (hr : ∀ u, Even (∑ v, m u v)) (g : V → Bool) : Even (railCut m g) := by
  let S := univ.filter fun u ↦ g u = true
  have hfalse : univ.filter (fun u ↦ g u = false) = Sᶜ := by
    ext u
    cases h : g u <;> simp [S, h]
  have hrows : Even (∑ u ∈ S, ∑ v, m u v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
        rw [sum_insert hu]
        simp only [Nat.even_add, hr u, ih]
  have hsplit :
      (∑ u ∈ S, ∑ v, m u v) =
        (∑ u ∈ S, ∑ v ∈ S, m u v) + railCut m g := by
    unfold railCut
    rw [show univ.filter (fun u ↦ g u = true) = S from rfl, hfalse]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    exact (sum_add_sum_compl S (m u)).symm
  rw [hsplit, Nat.even_add] at hrows
  exact hrows.mp (internal_even m hs hd S)

private theorem railCut_add {V : Type} [Fintype V]
    (a b : V → V → ℕ) (g : V → Bool) :
    railCut (fun u v ↦ a u v + b u v) g = railCut a g + railCut b g := by
  unfold railCut
  simp only [sum_add_distrib]

private theorem railCut_sum {V J : Type} [Fintype V] [Fintype J]
    (f : J → V → V → ℕ) (g : V → Bool) :
    railCut (fun u v ↦ ∑ j, f j u v) g = ∑ j, railCut (f j) g := by
  unfold railCut
  calc
    (∑ u ∈ univ.filter (fun u ↦ g u = true),
        ∑ v ∈ univ.filter (fun v ↦ g v = false), ∑ j, f j u v) =
        ∑ u ∈ univ.filter (fun u ↦ g u = true),
          ∑ j, ∑ v ∈ univ.filter (fun v ↦ g v = false), f j u v := by
            apply sum_congr rfl
            intro u _
            rw [sum_comm]
    _ = ∑ j, ∑ u ∈ univ.filter (fun u ↦ g u = true),
          ∑ v ∈ univ.filter (fun v ↦ g v = false), f j u v := by rw [sum_comm]

theorem walk_budget_iff_exact {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {k : ℕ} (hk : 0 < k) (hx : SubtourFeasible x)
    (hInt : ∀ u v, ∃ m : ℕ, 4 * (k : ℝ) * x u v = (m : ℝ)) :
    WalkBudget x k ↔
      ∃ f : Fin (3 * k) → V → V → ℕ,
        (∀ j u v, f j u v = f j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g →
          2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
        ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) = 4 * k * x u v := by
  constructor
  · rintro ⟨f, hf, hc, hb⟩
    choose m hm using hInt
    have hms (u v : V) : m u v = m v u := by
      apply Nat.cast_injective (R := ℝ)
      rw [← hm, ← hm, hx.symm]
    have hmd (u : V) : m u u = 0 := by
      apply Nat.cast_injective (R := ℝ)
      rw [← hm, hx.diag_zero]
      norm_num
    have hmr (u : V) : ∑ v, m u v = 8 * k := by
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_sum]
      simp_rw [← hm]
      rw [← mul_sum, hx.row_sum]
      push_cast
      ring
    have hle (u v : V) : (∑ j, f j u v) ≤ m u v := by
      exact_mod_cast (show ((∑ j, f j u v : ℕ) : ℝ) ≤ (m u v : ℝ) by
        rw [← hm]
        exact hb u v)
    let d := fun u v ↦ m u v - ∑ j, f j u v
    have hds (u v : V) : d u v = d v u := by
      simp only [d, hms u v]
      congr 1
      apply sum_congr rfl
      intro j _
      exact hf j u v
    have hdecomp (u v : V) : (∑ j, f j u v) + d u v = m u v := by
      exact Nat.add_sub_of_le (hle u v)
    have hme (g : V → Bool) : Even (railCut m g) :=
      railCut_even m hms hmd (fun u ↦ ⟨4 * k, by rw [hmr]; omega⟩) g
    have hdecomp_cut (g : V → Bool) :
        railCut m g = (∑ j, railCut (f j) g) + railCut d g := by
      calc
        railCut m g = railCut (fun u v ↦ (∑ j, f j u v) + d u v) g := by
          congr 1
          funext u v
          exact (hdecomp u v).symm
        _ = railCut (fun u v ↦ ∑ j, f j u v) g + railCut d g := railCut_add _ _ _
        _ = _ := by rw [railCut_sum]
    have hde (g : V → Bool) (hg : PathSubtour.Nonconstant g) : Even (railCut d g) := by
      have hs : Even (∑ j, railCut (f j) g) := by
        induction (univ : Finset (Fin (3 * k))) using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
            rw [sum_insert hj]
            simp only [Nat.even_add, (hc j g hg).2, ih]
      have hm' := hme g
      rw [hdecomp_cut, Nat.even_add] at hm'
      exact hm'.mp hs
    let j₀ : Fin (3 * k) := ⟨0, by omega⟩
    let f' := fun j u v ↦ if j = j₀ then f j u v + d u v else f j u v
    refine ⟨f', ?_, ?_, ?_⟩
    · intro j u v
      by_cases hj : j = j₀
      · subst j
        simp only [f', if_pos]
        rw [hf j₀ u v, hds u v]
      · simp [f', hj, hf j u v]
    · intro j g hg
      by_cases hj : j = j₀
      · subst j
        have heq : railCut (f' j₀) g = railCut (f j₀) g + railCut d g := by
          simp only [f', if_pos]
          exact railCut_add _ _ _
        rw [heq, Nat.even_add]
        refine ⟨(hc j₀ g hg).1.trans (Nat.le_add_right _ _), ?_⟩
        exact iff_of_true (hc j₀ g hg).2 (hde g hg)
      · simpa [f', hj] using hc j g hg
    · intro u v
      have hsum : ∑ j, f' j u v = (∑ j, f j u v) + d u v := by
        have hpoint (j : Fin (3 * k)) :
            f' j u v = f j u v + if j = j₀ then d u v else 0 := by
          by_cases hj : j = j₀ <;> simp [f', hj]
        simp_rw [hpoint, sum_add_distrib]
        simp
      rw [hsum, hdecomp, ← hm]
  · rintro ⟨f, hf, hc, hb⟩
    refine ⟨f, hf, hc, ?_⟩
    intro u v
    rw [hb]

#print axioms walk_budget_iff_exact

end
end RailBridge.Subdivision
