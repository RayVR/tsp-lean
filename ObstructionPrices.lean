import ForcedPrice

/-!
# Necessary edge mass for an integer price obstruction

The sum of the doubled vertex potentials is the target integer.
Measure the total projected mass of the edges above these prices.
A common parity permits a discount of one on a single edge.
Different parities give a discount of one half across a cut.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A violation requires mass one for mixed parity and one third for common parity. -/
theorem obstruction_prices (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℤ) (hs : ∀ i j, c i j = c j i) (M : ℤ)
    (hy : objective (fun i j => (c i j : ℝ)) (used U) < M)
    (hmin : ∀ x, SubtourFeasible x → (M:ℝ) - 1 < objective (fun i j => (c i j : ℝ)) x)
    (p : V → ℤ) (hM : ∑ i, p i = M) :
    let F := fun i j => if p i + p j < 2 * c i j then (1:ℝ) else 0
    1 ≤ 3 * objective F (used U) ∧
      ((∃ i j, p i % 2 ≠ p j % 2) → 1 ≤ objective F (used U)) := by
  intro F
  let C i j := (c i j : ℝ)
  let P i j := (p i:ℝ) + p j
  have hprice (x) (hx : SubtourFeasible x) : objective P x = 2 * M := by
    rw [objective_potential hx.symm hx.row_sum (fun i => (p i : ℝ)),← Int.cast_sum,hM]
  by_cases hpar : ∃ i j, p i % 2 ≠ p j % 2
  · suffices h : 1 ≤ objective F (used U) from ⟨by linarith,fun _ => h⟩
    apply le_of_not_gt
    intro hl
    let f i j : ℕ := if p i + p j < 2 * c i j then 1 else 0
    have hf (i j) : f i j = f j i := by simp only [f,add_comm (p i) (p j),hs i j]
    obtain ⟨x,hx,_,hz⟩ := below_one hu hn f hf (by simpa [f,F] using hl)
    obtain ⟨a,b,hab⟩ := hpar
    let A := univ.filter fun i => p i % 2 = p a % 2
    have hne : A.Nonempty := ⟨a,by simp [A]⟩
    have hpr : A ≠ univ := fun he =>
      hab (mem_filter.mp (show b ∈ A by rw [he]; exact mem_univ b)).2.symm
    have hbound : objective (fun i j => 2 * C i j + delta A i j) x ≤ objective P x := by
      unfold objective
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : p i + p j < 2 * c i j
      · simp [hz i j (by simp [f,h])]
      apply mul_le_mul_of_nonneg_right _ (hx.nonneg i j)
      have hle : 2 * C i j ≤ P i j := by
        unfold C P
        exact_mod_cast le_of_not_gt h
      simp only [delta]
      split
      · rename_i hcross
        have hdiff : p i % 2 ≠ p j % 2 := by
          intro he
          simp [A,he] at hcross
        unfold C P
        exact_mod_cast (show 2 * c i j + 1 ≤ p i + p j by omega)
      simpa using hle
    rw [objective_add,objective_mul,objective_delta hx.symm,hprice x hx] at hbound
    have hmin' : (M:ℝ) - 1 < objective C x := hmin x hx
    linarith [hx.subtour A hne hpr]
  refine ⟨le_of_not_gt fun hl => ?_,fun h => (hpar h).elim⟩
  have hcheap : ∃ i j, i ≠ j ∧ 2 * c i j < p i + p j := by
    apply Classical.byContradiction
    intro hno
    have h : objective P (used U) ≤ objective (fun i j => 2 * C i j) (used U) := by
      unfold objective
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · simp [hij,hu.diagonal]
      apply mul_le_mul_of_nonneg_right _ (hu.feasible.nonneg _ _)
      simp only [C,P]
      have hi : p i + p j ≤ 2 * c i j := le_of_not_gt fun h => hno ⟨i,j,hij,h⟩
      exact_mod_cast hi
    rw [hprice _ hu.feasible,objective_mul] at h
    change objective C (used U) < M at hy
    linarith
  obtain ⟨a,b,hab,hlo⟩ := hcheap
  have he : p a % 2 = p b % 2 := Classical.byContradiction fun h => hpar ⟨a,b,h⟩
  have hdiff : 2 * C a b + 2 ≤ (p a:ℝ) + p b := by
    unfold C
    exact_mod_cast (show 2 * c a b + 2 ≤ p a + p b by omega)
  let q i := (p i:ℝ)/2
  have hF : (fun i j => if q i + q j < C i j then (1:ℝ) else 0) = F := by
    funext i j
    have ht : q i + q j < C i j ↔ p i + p j < 2 * c i j := by
      unfold q C
      rw [← add_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      norm_cast
    simp only [ht,F]
  obtain ⟨x,hx,_,hb⟩ := path_price hu hn C (fun i j => by simp [C,hs i j])
    q (by rw [hF]; exact hl) hab
  have hq : 2 * ∑ i, q i = (M:ℝ) := by
    unfold q
    rw [← sum_div,← Int.cast_sum,hM]
    ring
  rw [hq] at hb
  have hmin' : (M:ℝ) - 1 < objective C x := hmin x hx
  unfold q at hb
  linarith

#print axioms obstruction_prices
end
end HalfCuts
