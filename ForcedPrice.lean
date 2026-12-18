import EndCycle

/-!
# Fractional paths in a triple projection

Remove edges of total projected weight less than one third.
The remaining graph admits a fractional Hamiltonian path
between each pair of distinct vertices. A closing edge gives
an upper bound on the objective after a change of potential.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The removal of edges of total weight below one third permits each pair of ends. -/
theorem robust_path (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hs : ∀ i j, f i j = f j i)
    (hl : 3 * objective (fun i j => (f i j : ℝ)) (used U) < 1)
    {a b : V} (hab : a ≠ b) :
    ∃ x, SubtourFeasible x ∧ x a b = 1 ∧ ∀ i j, 0 < f i j → x i j = edgeInd a b i j := by
  classical
  apply separator_path hn f hs _ hab
  intro J fj hj A hne hd hp
  have h := hu.robust_support_bound hj (fun i j => (f i j : ℝ))
    (fun i j => Nat.cast_nonneg _) (fun i j => by simp only [hs i j]) A hne hd
    (fun i j hij u hu v hv => by dsimp; exact_mod_cast Nat.succ_le_of_lt (hp i j hij u hu v hv))
  have hlt : ((2 * Fintype.card J + ∑ j, (A j).card : ℕ) : ℝ) <
      ↑(Fintype.card V + 1) := by
    push_cast
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

/-- Each edge of the projection can have weight one in a supported subtour point. -/
theorem supported_edge (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {a b : V} (hab : used U a b ≠ 0) :
    ∃ x, SubtourFeasible x ∧ x a b = 1 ∧ ∀ i j, used U i j = 0 → x i j = 0 := by
  let f (i j : V) : ℕ := if used U i j = 0 then 1 else 0
  have hs (i j : V) : f i j = f j i := by simp only [f,hu.symmetric i j]
  have hz : objective (fun i j => (f i j : ℝ)) (used U) = 0 := by
    have h (i j) : (f i j : ℝ) * used U i j = 0 := by
      unfold f
      split <;> simp_all only [mul_zero,Nat.cast_zero,zero_mul]
    simp [objective,h]
  have hne : a ≠ b := by rintro rfl; exact hab (hu.diagonal a)
  obtain ⟨x,hx,h1,h⟩ := robust_path hu hn f hs (by rw [hz]; norm_num) hne
  refine ⟨x,hx,h1,?_⟩
  intro i j hij
  have h₁ : ¬ (i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; contradiction
  have h₂ : ¬ (i = b ∧ j = a) := by
    rintro ⟨rfl,rfl⟩
    exact hab ((hu.symmetric _ _).trans hij)
  rw [h i j (by simp [f,hij])]
  simp [edgeInd,h₁,h₂]

/-- A potential bounds the cost of the path. The closing edge can have a discount. -/
theorem path_price (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (p : V → ℝ)
    (hl : 3 * objective (fun i j => if p i + p j < c i j then 1 else 0) (used U) < 1)
    {a b : V} (hab : a ≠ b) :
    ∃ x, SubtourFeasible x ∧ x a b = 1 ∧
      objective c x ≤ 2 * (∑ i, p i) + c a b - (p a + p b) := by
  let f i j : ℕ := if p i + p j < c i j then 1 else 0
  have hf (i j) : f i j = f j i := by simp only [f,add_comm (p i) (p j),hs i j]
  obtain ⟨x,hx,h1,h⟩ := robust_path hu hn f hf (by simpa [f] using hl) hab
  refine ⟨x,hx,h1,?_⟩
  let P i j := p i + p j
  have hp (i j : V) : P i j = P j i := add_comm _ _
  have hle : objective c x + objective P (edgeInd a b) ≤
      objective P x + objective c (edgeInd a b) := by
    unfold objective
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hi : P i j < c i j
    · rw [h i j (by simp [f,show p i + p j < c i j from hi]),add_comm]
    have he := edgeInd_le_of_one hx hab h1 i j
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hi)) (sub_nonneg.mpr he)]
  rw [objective_edgeInd hp,objective_edgeInd hs,objective_potential hx.symm hx.row_sum p] at hle
  change objective c x + (p a + p b) ≤ _ at hle
  linarith

#print axioms robust_path
#print axioms supported_edge
#print axioms path_price
end
end HalfCuts
