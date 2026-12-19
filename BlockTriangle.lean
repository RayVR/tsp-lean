import TwoLegShore
import PathLawGlue

/-!
# Identities for three tight blocks

The weight of the cut of each of the three blocks in `A ⊕ B ⊕ C` is `2`.
Then the three cross sums between pairs of blocks are each equal to `1`.
For each vertex in `A` or `B`, the exterior sum is equal to the sum of weights to the other two blocks.
For each vertex in `C`, the weights from `A`, the weights from `B`, and the internal row sum add to `2`.
For a symmetric cost `c`, the Held-Karp objective separates into three internal objectives and three cross sums.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

private lemma sum_compl_inA {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : (A ⊕ B ⊕ C) → ℝ) :
    (∑ w ∈ (univ.image (Sum.inl : A → A ⊕ B ⊕ C))ᶜ, f w) =
      (∑ v : B, f (Sum.inr (Sum.inl v))) + (∑ t : C, f (Sum.inr (Sum.inr t))) := by
  let SB : Finset (A ⊕ B ⊕ C) := univ.image fun v : B => Sum.inr (Sum.inl v)
  let SC : Finset (A ⊕ B ⊕ C) := univ.image fun t : C => Sum.inr (Sum.inr t)
  have hcompl : (univ.image (Sum.inl : A → A ⊕ B ⊕ C))ᶜ = SB ∪ SC := by
    ext z
    rcases z with u | v | t <;> simp [SB, SC]
  have hdisj : Disjoint SB SC := by
    rw [Finset.disjoint_left]
    intro z hzB hzC
    rcases mem_image.mp hzB with ⟨v, _, rfl⟩
    rcases mem_image.mp hzC with ⟨t, _, ht⟩
    cases ht
  rw [hcompl, sum_union hdisj]
  congr 1
  · exact sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))
  · exact sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))

private lemma sum_compl_inB {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : (A ⊕ B ⊕ C) → ℝ) :
    (∑ w ∈ (univ.image fun v : B => (Sum.inr (Sum.inl v) : A ⊕ B ⊕ C))ᶜ, f w) =
      (∑ u : A, f (Sum.inl u)) + (∑ t : C, f (Sum.inr (Sum.inr t))) := by
  let SA : Finset (A ⊕ B ⊕ C) := univ.image Sum.inl
  let SC : Finset (A ⊕ B ⊕ C) := univ.image fun t : C => Sum.inr (Sum.inr t)
  have hcompl : (univ.image fun v : B => (Sum.inr (Sum.inl v) : A ⊕ B ⊕ C))ᶜ = SA ∪ SC := by
    ext z
    rcases z with u | v | t <;> simp [SA, SC]
  have hdisj : Disjoint SA SC := by
    rw [Finset.disjoint_left]
    intro z hzA hzC
    rcases mem_image.mp hzA with ⟨u, _, rfl⟩
    rcases mem_image.mp hzC with ⟨t, _, ht⟩
    cases ht
  rw [hcompl, sum_union hdisj]
  congr 1
  · exact sum_image (fun _ _ _ _ h => Sum.inl.inj h)
  · exact sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))

private lemma sum_compl_inC {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : (A ⊕ B ⊕ C) → ℝ) :
    (∑ w ∈ (univ.image fun t : C => (Sum.inr (Sum.inr t) : A ⊕ B ⊕ C))ᶜ, f w) =
      (∑ u : A, f (Sum.inl u)) + (∑ v : B, f (Sum.inr (Sum.inl v))) := by
  let SA : Finset (A ⊕ B ⊕ C) := univ.image Sum.inl
  let SB : Finset (A ⊕ B ⊕ C) := univ.image fun v : B => Sum.inr (Sum.inl v)
  have hcompl : (univ.image fun t : C => (Sum.inr (Sum.inr t) : A ⊕ B ⊕ C))ᶜ = SA ∪ SB := by
    ext z
    rcases z with u | v | t <;> simp [SA, SB]
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases mem_image.mp hzA with ⟨u, _, rfl⟩
    rcases mem_image.mp hzB with ⟨v, _, hv⟩
    cases hv
  rw [hcompl, sum_union hdisj]
  congr 1
  · exact sum_image (fun _ _ _ _ h => Sum.inl.inj h)
  · exact sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))

/-- Show that the three cross sums between three tight blocks in `A ⊕ B ⊕ C` are each equal to `1`. -/
theorem block_triangle_cross_sums {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {x : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hA : FractionalCuts.cutWeight x (univ.image (Sum.inl : A → A ⊕ B ⊕ C)) = 2)
    (hB : FractionalCuts.cutWeight x
      (univ.image fun v : B => (Sum.inr (Sum.inl v) : A ⊕ B ⊕ C)) = 2)
    (hC : FractionalCuts.cutWeight x
      (univ.image fun t : C => (Sum.inr (Sum.inr t) : A ⊕ B ⊕ C)) = 2) :
    (∑ u : A, ∑ t : C, x (Sum.inl u) (Sum.inr (Sum.inr t))) = 1 ∧
    (∑ u : A, ∑ v : B, x (Sum.inl u) (Sum.inr (Sum.inl v))) = 1 ∧
    (∑ v : B, ∑ t : C, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) = 1 := by
  have heqA :
      (∑ u : A, ∑ v : B, x (Sum.inl u) (Sum.inr (Sum.inl v))) +
        (∑ u : A, ∑ t : C, x (Sum.inl u) (Sum.inr (Sum.inr t))) = 2 := by
    have h1 := RailBridge.cutWeight_inl x
    rw [hA] at h1
    simp only [Fintype.sum_sum_type, sum_add_distrib] at h1
    exact h1.symm
  have heqB :
      (∑ u : A, ∑ v : B, x (Sum.inl u) (Sum.inr (Sum.inl v))) +
        (∑ v : B, ∑ t : C, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) = 2 := by
    have h1 : FractionalCuts.cutWeight x
        (univ.image fun v : B => (Sum.inr (Sum.inl v) : A ⊕ B ⊕ C)) =
        (∑ u : A, ∑ v : B, x (Sum.inl u) (Sum.inr (Sum.inl v))) +
        (∑ v : B, ∑ t : C, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) := by
      unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
      rw [sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))]
      simp_rw [sum_compl_inB]
      rw [sum_add_distrib]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hx.symm _ _
    linarith
  have heqC :
      (∑ u : A, ∑ t : C, x (Sum.inl u) (Sum.inr (Sum.inr t))) +
        (∑ v : B, ∑ t : C, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) = 2 := by
    have h1 : FractionalCuts.cutWeight x
        (univ.image fun t : C => (Sum.inr (Sum.inr t) : A ⊕ B ⊕ C)) =
        (∑ u : A, ∑ t : C, x (Sum.inl u) (Sum.inr (Sum.inr t))) +
        (∑ v : B, ∑ t : C, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) := by
      unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
      rw [sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))]
      simp_rw [sum_compl_inC]
      rw [sum_add_distrib]
      congr 1
      · rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => hx.symm _ _
      · rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun t _ => hx.symm _ _
    linarith
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The totals to the other two blocks give the exterior sum at a city in the first block. -/
theorem block_triangle_ext_A {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ) :
    ∀ u : A,
      (∑ t : C, x (Sum.inl u) (Sum.inr (Sum.inr t))) +
        (∑ v : B, x (Sum.inl u) (Sum.inr (Sum.inl v))) =
        ∑ v ∈ (univ.image (Sum.inl : A → A ⊕ B ⊕ C))ᶜ, x (Sum.inl u) v := by
  intro u
  rw [sum_compl_inA, add_comm]

/-- The two totals give the exterior sum at a city in the second block. -/
theorem block_triangle_ext_B {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {x : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x) :
    ∀ v : B,
      (∑ t : C, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) +
        (∑ u : A, x (Sum.inl u) (Sum.inr (Sum.inl v))) =
        ∑ u ∈ (univ.image fun w : B => (Sum.inr (Sum.inl w) : A ⊕ B ⊕ C))ᶜ,
          x (Sum.inr (Sum.inl v)) u := by
  intro v
  rw [sum_compl_inB, add_comm]
  congr 1
  exact sum_congr rfl fun u _ => hx.symm _ _

/-- Show that the sums from `A` and `B` plus the internal row sum in `C` add to `2`. -/
theorem block_triangle_row_C {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {x : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x) :
    ∀ t : C,
      (∑ u : A, x (Sum.inl u) (Sum.inr (Sum.inr t))) +
        (∑ v : B, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) +
        (∑ s : C, x (Sum.inr (Sum.inr t)) (Sum.inr (Sum.inr s))) = 2 := by
  intro t
  have hrow := hx.row_sum (Sum.inr (Sum.inr t))
  simp only [Fintype.sum_sum_type] at hrow
  have hA :
      (∑ u : A, x (Sum.inl u) (Sum.inr (Sum.inr t))) =
        ∑ u : A, x (Sum.inr (Sum.inr t)) (Sum.inl u) :=
    sum_congr rfl fun u _ => hx.symm _ _
  have hB :
      (∑ v : B, x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) =
        ∑ v : B, x (Sum.inr (Sum.inr t)) (Sum.inr (Sum.inl v)) :=
    sum_congr rfl fun v _ => hx.symm _ _
  rw [hA, hB]
  linarith

/-- The Held-Karp objective is the sum of three internal objectives and three cross costs. -/
theorem block_triangle_objective {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {c x : (A ⊕ B ⊕ C) → (A ⊕ B ⊕ C) → ℝ}
    (hc : ∀ u v, c u v = c v u)
    (hx : FractionalCuts.SubtourFeasible x) :
    FractionalCuts.objective c x =
      FractionalCuts.objective
        (fun u₁ u₂ : A => c (Sum.inl u₁) (Sum.inl u₂))
        (fun u₁ u₂ : A => x (Sum.inl u₁) (Sum.inl u₂)) +
      FractionalCuts.objective
        (fun v₁ v₂ : B => c (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inl v₂)))
        (fun v₁ v₂ : B => x (Sum.inr (Sum.inl v₁)) (Sum.inr (Sum.inl v₂))) +
      FractionalCuts.objective
        (fun t₁ t₂ : C => c (Sum.inr (Sum.inr t₁)) (Sum.inr (Sum.inr t₂)))
        (fun t₁ t₂ : C => x (Sum.inr (Sum.inr t₁)) (Sum.inr (Sum.inr t₂))) +
      (∑ u : A, ∑ t : C, x (Sum.inl u) (Sum.inr (Sum.inr t)) * c (Sum.inl u) (Sum.inr (Sum.inr t))) +
      (∑ u : A, ∑ v : B, x (Sum.inl u) (Sum.inr (Sum.inl v)) * c (Sum.inl u) (Sum.inr (Sum.inl v))) +
      (∑ v : B, ∑ t : C,
        x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t)) *
          c (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) := by
  rw [RailBridge.objective_sum hc hx.symm]
  rw [RailBridge.objective_sum
    (fun w₁ w₂ => hc (Sum.inr w₁) (Sum.inr w₂))
    (fun w₁ w₂ => hx.symm (Sum.inr w₁) (Sum.inr w₂))]
  have hcrossA :
      (∑ u : A, ∑ w : B ⊕ C, c (Sum.inl u) (Sum.inr w) * x (Sum.inl u) (Sum.inr w)) =
        (∑ u : A, ∑ v : B,
          x (Sum.inl u) (Sum.inr (Sum.inl v)) * c (Sum.inl u) (Sum.inr (Sum.inl v))) +
        (∑ u : A, ∑ t : C,
          x (Sum.inl u) (Sum.inr (Sum.inr t)) * c (Sum.inl u) (Sum.inr (Sum.inr t))) := by
    simp only [Fintype.sum_sum_type, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_comm _ _
    · exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => mul_comm _ _
  have hcrossBC :
      (∑ v : B, ∑ t : C,
        c (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t)) *
          x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) =
      (∑ v : B, ∑ t : C,
        x (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t)) *
          c (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr t))) :=
    sum_congr rfl fun v _ => sum_congr rfl fun t _ => mul_comm _ _
  rw [hcrossA, hcrossBC]
  ring

#print axioms block_triangle_cross_sums
#print axioms block_triangle_ext_A
#print axioms block_triangle_ext_B
#print axioms block_triangle_row_C
#print axioms block_triangle_objective

end

end TightChain
