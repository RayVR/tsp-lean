import OddMatching

/-!
# Fractional matchings on copies of a vertex

Give each pair of copies the same share of the edge weight.
Edges in a group of copies supply the rest of the degree at each copy.
-/

namespace OddMatching
open Finset FractionalCuts

/-- Each copy has total incident weight two. -/
theorem copy_scale {V : Type} [Fintype V] [DecidableEq V]
    (z : V → V → ℝ) (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (hp : ∀ i j, 0 ≤ z i j) (m : V → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hrow : ∀ i, (∑ j, z i j) ≤ 2 * m i) :
    ∃ A : V → V → ℝ, (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧
      (∀ i j, i ≠ j → (m i : ℝ) * m j * A i j = z i j) ∧
      ∀ i, (∑ j, (m j : ℝ) * A i j) - A i i = 2 := by
  have hm2 : ∀ i, (2 : ℝ) ≤ m i := fun i => by exact_mod_cast hm i
  have hmpos : ∀ i, (0 : ℝ) < m i := fun i => by linarith [hm2 i]
  have hm1pos : ∀ i, (0 : ℝ) < (m i : ℝ) - 1 := fun i => by linarith [hm2 i]
  let A : V → V → ℝ := fun i j =>
    if i = j then (2 - (∑ k, z i k) / m i) / ((m i : ℝ) - 1)
    else z i j / ((m i : ℝ) * m j)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp only [A, h, h', ↓reduceIte]
      rw [hs i j, mul_comm]
  · intro i j
    by_cases h : i = j
    · simp only [A, h, ↓reduceIte]
      refine div_nonneg ?_ (hm1pos j).le
      have hdiv : (∑ k, z j k) / (m j : ℝ) ≤ 2 := (div_le_iff₀ (hmpos j)).2 (hrow j)
      linarith
    · simp only [A, h, ↓reduceIte]
      exact div_nonneg (hp i j) (mul_pos (hmpos i) (hmpos j)).le
  · intro i j hij
    simp only [A, hij, ↓reduceIte]
    exact mul_div_cancel₀ _ (mul_pos (hmpos i) (hmpos j)).ne'
  · intro i
    rw [← add_sum_erase univ (fun j => (m j : ℝ) * A i j) (mem_univ i)]
    have hoff : ∑ j ∈ univ.erase i, (m j : ℝ) * A i j = (∑ j, z i j) / m i := by
      have hterm : ∀ j ∈ univ.erase i, (m j : ℝ) * A i j = z i j / m i := by
        intro j hj
        have hij : i ≠ j := (ne_of_mem_erase hj).symm
        simp only [A, hij, ↓reduceIte]
        have hmi : (m i : ℝ) ≠ 0 := (hmpos i).ne'
        have hmj : (m j : ℝ) ≠ 0 := (hmpos j).ne'
        field_simp
        ring
      rw [sum_congr rfl hterm, ← sum_div]
      have hsum := add_sum_erase univ (z i) (mem_univ i)
      rw [hd i, zero_add] at hsum
      rw [hsum]
    rw [hoff]
    simp only [A, ↓reduceIte]
    have hmi : (m i : ℝ) ≠ 0 := (hmpos i).ne'
    have hm1ne : (m i : ℝ) - 1 ≠ 0 := (hm1pos i).ne'
    field_simp
    ring

#print axioms copy_scale

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The objective value on vertex copies is equal to the objective value of the scaled base matrix. -/
theorem copy_value (m : V → ℕ) (A z : V → V → ℝ)
    (hscale : ∀ i j, i ≠ j → (m i : ℝ) * m j * A i j = z i j)
    (Y : (Σ v, Fin (m v)) → (Σ v, Fin (m v)) → ℝ)
    (ho : ∀ p q, p ≠ q → Y p q = A p.1 q.1)
    (c : V → V → ℝ) (hc : ∀ i, c i i = 0) :
    objective (fun p q => c p.1 q.1) Y = objective c z := by
  unfold objective
  congr 1
  simp_rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hc]
  · have hblock : ∀ (a : Fin (m i)) (b : Fin (m j)),
        c i j * Y ⟨i, a⟩ ⟨j, b⟩ = c i j * A i j := fun a b => by
      rw [ho ⟨i, a⟩ ⟨j, b⟩ fun h => hij (congrArg Sigma.fst h)]
    simp_rw [hblock, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hscale i j hij]
    ring

omit [DecidableEq V] in
/-- The row sum at a vertex copy is equal to the weighted row sum minus the diagonal entry. -/
theorem copy_row (m : V → ℕ) (A : V → V → ℝ)
    (Y : (Σ v, Fin (m v)) → (Σ v, Fin (m v)) → ℝ)
    (ho : ∀ p q, p ≠ q → Y p q = A p.1 q.1)
    (hd : ∀ p, Y p p = 0) (p : Σ v, Fin (m v)) :
    ∑ q, Y p q = (∑ j, (m j : ℝ) * A p.1 j) - A p.1 p.1 := by
  classical
  have hY : ∑ q, Y p q = ∑ q ∈ univ.erase p, A p.1 q.1 := by
    rw [← add_sum_erase univ (fun q => Y p q) (mem_univ p), hd p, zero_add]
    exact sum_congr rfl fun q hq => ho p q (ne_of_mem_erase hq).symm
  have hA : A p.1 p.1 + ∑ q ∈ univ.erase p, A p.1 q.1 = ∑ j, (m j : ℝ) * A p.1 j := by
    rw [add_sum_erase univ (fun q => A p.1 q.1) (mem_univ p), Fintype.sum_sigma]
    simp [nsmul_eq_mul]
  linarith

#print axioms copy_value
#print axioms copy_row

end OddMatching
