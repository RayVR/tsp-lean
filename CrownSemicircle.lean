import CrownCuts

/-!
Semicircle cuts pay for the diameter edges of the crown.
-/

namespace Crown

open Finset FractionalCuts CutObjectives

noncomputable section

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {f : V → Cell k}

private theorem diameter_split (f : V → Cell k) (q : Fin (2 * k)) {u v : V}
    (hindex : (f u).1 = (f v).1) (hbool : (f u).2 ≠ (f v).2) :
    delta (semicircle f q) u v = 1 := by
  unfold delta semicircle
  simp only [mem_filter, mem_univ, true_and]
  rw [hindex]
  cases hu : (f u).2 <;> cases hv : (f v).2 <;> simp_all <;> omega

/-- One semicircle cut contains the full diameter objective. -/
theorem diameter_le (hx : SubtourFeasible x) (f : V → Cell k) (i : Fin (2 * k)) :
    objective (fun u v => diameter (f u) (f v)) x ≤
      cutWeight x (semicircle f i) := by
  rw [← objective_delta hx.symm]
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_right _ (hx.nonneg u v)
  change diameter (f u) (f v) ≤ delta (semicircle f i) u v
  by_cases hd : (f u).1 = (f v).1 ∧ (f u).2 ≠ (f v).2
  · rw [show diameter (f u) (f v) = 1 by simp [diameter, hd],
      diameter_split f i hd.1 hd.2]
  · rw [show diameter (f u) (f v) = 0 by simp [diameter, hd]]
    exact delta_nonneg _ _ _

private theorem two_semicircles_of_lt (hx : SubtourFeasible x)
    (hf : Function.Surjective f) (i j : Fin (2 * k)) (hij : i < j) :
    2 + 2 * objective (fun u v => diameter (f u) (f v)) x ≤
      cutWeight x (semicircle f i) + cutWeight x (semicircle f j) := by
  let A : Finset V := univ.filter fun v => i ≤ (f v).1 ∧ (f v).1 < j
  obtain ⟨a, ha⟩ := hf (i, false)
  obtain ⟨b, hb⟩ := hf (j, false)
  have haA : a ∈ A := by simp [A, ha, hij]
  have hbA : b ∉ A := by simp [A, hb]
  have hnonempty : A.Nonempty := ⟨a, haA⟩
  have hproper : A ≠ univ := fun heq => hbA (by rw [heq]; exact mem_univ b)
  have hcut := hx.subtour A hnonempty hproper
  have hxor (w : V) :
      w ∈ A ↔
        ((w ∈ semicircle f i ∧ w ∉ semicircle f j) ∨
          (w ∉ semicircle f i ∧ w ∈ semicircle f j)) := by
    simp only [A, semicircle, mem_filter, mem_univ, true_and]
    by_cases hwi : (f w).1 < i <;> by_cases hwj : (f w).1 < j <;>
      cases hw : (f w).2 <;> simp_all [not_lt] <;> omega
  have hpoint (u v : V) :
      delta A u v + 2 * diameter (f u) (f v) ≤
        delta (semicircle f i) u v + delta (semicircle f j) u v := by
    by_cases hd : (f u).1 = (f v).1 ∧ (f u).2 ≠ (f v).2
    · have hA : delta A u v = 0 := by
        unfold delta A
        simp [hd.1]
      rw [hA, diameter_split f i hd.1 hd.2, diameter_split f j hd.1 hd.2]
      norm_num [diameter, hd]
    · have hdiam : diameter (f u) (f v) = 0 := by simp [diameter, hd]
      rw [hdiam]
      norm_num
      by_cases hui : u ∈ semicircle f i <;> by_cases huj : u ∈ semicircle f j <;>
        by_cases hvi : v ∈ semicircle f i <;> by_cases hvj : v ∈ semicircle f j <;>
        simp_all [delta]
  have hobjective :
      objective (fun u v => delta A u v + 2 * diameter (f u) (f v)) x ≤
        objective (fun u v =>
          delta (semicircle f i) u v + delta (semicircle f j) u v) x := by
    unfold objective
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_right (hpoint u v) (hx.nonneg u v)
  rw [objective_add, objective_mul, objective_delta hx.symm,
    objective_add, objective_delta hx.symm, objective_delta hx.symm] at hobjective
  linarith

/-- Two different semicircle cuts pay for a cut and two diameter objectives. -/
theorem two_semicircles (hx : SubtourFeasible x) (hf : Function.Surjective f)
    (i j : Fin (2 * k)) (hij : i ≠ j) :
    2 + 2 * objective (fun u v => diameter (f u) (f v)) x ≤
      cutWeight x (semicircle f i) + cutWeight x (semicircle f j) := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact two_semicircles_of_lt hx hf i j hij
  · have h := two_semicircles_of_lt hx hf j i hji
    linarith

#print axioms diameter_le
#print axioms two_semicircles

end

end Crown
