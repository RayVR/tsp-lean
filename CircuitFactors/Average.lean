import RepairTours
import TerminalSearch.Expansion

namespace RailBridge.Paired

open Finset Uniform TSPRealTours FractionalCuts
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] {g : E → V × V} {n : ℕ}

/-- Complementary even rows give twelve times `n` tours with mean cost at most four thirds. -/
theorem average_pair_tours (o : V) (hg : Quartic g) (hn : 0 < n)
    (X : Fin n → Finset E) (he : ∀ i, EvenState g (X i))
    (hr : ∀ P : Finset E,
      6 * (∑ i, (repairRank g (X i) P + repairRank g (univ \ X i) P)) ≤ n * P.card) :
    ∃ l : Fin 6 × Fin n × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / (12 * (n : ℝ)) ≤
        4 / 3 * objective c (graphPoint 4 g) := by
  let S : Fin 6 × Fin n × Bool → Finset E := fun a =>
    if a.2.2 then X a.2.1 else univ \ X a.2.1
  let b : E → ℕ := fun _ => 8 * n
  have hcopies (e : E) : copies S e = 6 * n := by
    rw [copies, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ _a : Fin 6, ∑ i : Fin n,
      ((if e ∈ X i then 1 else 0) + if e ∈ univ \ X i then 1 else 0)) = 6 * n
    have hi : (∑ i : Fin n,
        ((if e ∈ X i then 1 else 0) + if e ∈ univ \ X i then 1 else 0)) = n := by
      calc
        _ = ∑ _i : Fin n, 1 := by
          apply sum_congr rfl
          intro i _
          by_cases h : e ∈ X i <;> simp [h]
        _ = n := by simp
    rw [hi]
    simp
  have hrows : ∀ a, EvenState g (S a) := by
    rintro ⟨i, j, d⟩
    cases d
    · exact even_compl_of_even hg (he j)
    · exact he j
  have hcap (e : E) : copies S e ≤ b e := by
    rw [hcopies]
    simp only [b]
    omega
  have hrank (P : Finset E) :
      (∑ a, repairRank g (S a) P) ≤ ∑ e ∈ P, (b e - copies S e) / 2 := by
    have h := hr P
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [S, Bool.false_eq_true, if_false, if_true, sum_add_distrib, sum_const,
      nsmul_eq_mul]
    rw [show (∑ e ∈ P, (b e - copies S e) / 2) = n * P.card by
      calc
        _ = ∑ _e ∈ P, n := by
          apply sum_congr rfl
          intro e _
          rw [hcopies]
          simp only [b]
          omega
        _ = n * P.card := by simp [Nat.mul_comm]]
    rw [← Nat.mul_add, ← sum_add_distrib]
    exact h
  obtain ⟨l, hl, hcost⟩ := repair_tours (S := S) (b := b) o
    (connected_of_four_cuts hg.cuts) hrows hcap hrank
  refine ⟨l, hl, fun c hs hd hn' ht => ?_⟩
  have hc := hcost c hs hd hn' ht
  rw [graphPoint_cost 4 g c hs]
  simp only [b, Nat.cast_mul, Nat.cast_ofNat] at hc
  rw [← mul_sum] at hc
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    (∑ i, pathCost c o (l i) o) / (12 * (n : ℝ))
        ≤ ((8 : ℝ) * n * ∑ e, c (g e).1 (g e).2) / (12 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = 4 / 3 * (2 / 4 * ∑ e, c (g e).1 (g e).2) := by
      field_simp
      ring

#print axioms average_pair_tours

end
end RailBridge.Paired
