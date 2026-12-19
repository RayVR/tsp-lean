import RailWalkBudget

/-!
# Walk budgets for finite averages

A common replication scale combines finite walk budgets into one budget.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

noncomputable section

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq J] [Nonempty J]

theorem walk_budget_of_average {x : V → V → ℝ} {M : J → V → V → ℝ}
    (he : ∀ u w, (∑ j, M j u w) = (Fintype.card J : ℝ) * x u w)
    (hb : ∀ j, ∃ k : ℕ, 0 < k ∧ WalkBudget (M j) k) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  classical
  choose k hk B using hb
  choose f hsym hcut hbound using B
  let K := ∏ j, k j
  let q := fun j => ∏ i ∈ (univ.erase j), k i
  have hq (j : J) : k j * q j = K := by
    exact mul_prod_erase univ k (mem_univ j)
  have hK : 0 < K := prod_pos fun j _ => hk j
  let E := Σ j : J, Fin (q j) × Fin (3 * k j)
  have hE : Fintype.card E = 3 * (K * Fintype.card J) := by
    simp only [E, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    calc
      (∑ j, q j * (3 * k j)) = ∑ _j : J, 3 * K := by
        apply sum_congr rfl
        intro j _
        calc
          q j * (3 * k j) = 3 * (q j * k j) := by ring
          _ = 3 * K := by rw [mul_comm (q j), hq j]
      _ = 3 * (K * Fintype.card J) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        simp [mul_assoc, mul_comm, mul_left_comm]
  let e : E ≃ Fin (3 * (K * Fintype.card J)) :=
    Fintype.equivOfCardEq (by simpa using hE)
  let F : Fin (3 * (K * Fintype.card J)) → V → V → ℕ :=
    fun t u w => f (e.symm t).1 (e.symm t).2.2 u w
  have hcast : ((K * Fintype.card J : ℕ) : ℝ) =
      (K : ℝ) * (Fintype.card J : ℝ) := by norm_num
  refine ⟨K * Fintype.card J, Nat.mul_pos hK Fintype.card_pos, F, ?_, ?_, ?_⟩
  · intro t u w
    exact hsym (e.symm t).1 (e.symm t).2.2 u w
  · intro t g hg
    exact hcut (e.symm t).1 (e.symm t).2.2 g hg
  intro u w
  have hsum : (∑ t, F t u w) = ∑ j, q j * ∑ s, f j s u w := by
    have hreindex := e.symm.sum_comp (fun z : E => f z.1 z.2.2 u w)
    change (∑ t, f (e.symm t).1 (e.symm t).2.2 u w) = _
    rw [hreindex]
    simp only [F, E, Fintype.sum_sigma, Fintype.sum_prod_type, sum_const]
    simp [nsmul_eq_mul]
  rw [hsum, Nat.cast_sum]
  rw [hcast]
  calc
    (∑ j, ((q j * ∑ s, f j s u w : ℕ) : ℝ)) =
        ∑ j, (q j : ℝ) * ((∑ s, f j s u w : ℕ) : ℝ) := by
          apply sum_congr rfl
          intro j _
          push_cast
          rfl
    _ ≤ ∑ j, (q j : ℝ) * (4 * (k j : ℝ) * M j u w) := by
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hbound j u w) (Nat.cast_nonneg _)
    _ = 4 * (K * Fintype.card J) * x u w := by
      calc
        (∑ j, (q j : ℝ) * (4 * (k j : ℝ) * M j u w)) =
            ∑ j, 4 * (K : ℝ) * M j u w := by
              apply sum_congr rfl
              intro j _
              have hqR : (q j : ℝ) * (k j : ℝ) = K := by
                exact_mod_cast (show q j * k j = K by rw [mul_comm, hq j])
              rw [← hqR]
              ring
        _ = 4 * (K : ℝ) * ∑ j, M j u w := by rw [mul_sum]
        _ = _ := by rw [he]; ring

#print axioms walk_budget_of_average

end
end RailBridge.Subdivision
