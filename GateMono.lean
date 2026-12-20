import GateRank

/-!
# Price limits when gates and arms have one color

The two projections give lower bounds on the number of arm repairs and on the number of long link repairs.
-/

namespace GateRing
open Finset RailBridge

private theorem sum_scale {K : Type} [Fintype K] {w : E → ℕ} {f : I → K → ℕ} {c n : ℕ}
    (H : Finset E) (hn : n ≤ ∑ i, ∑ k, f i k) (hl : ∀ i, c * ∑ k, f i k ≤ spend w H i) :
    c * n ≤ ∑ e ∈ H, w e := by
  rw [spend_total]
  calc
    c * n ≤ c * ∑ i, ∑ k, f i k := Nat.mul_le_mul_left c hn
    _ = ∑ i, c * ∑ k, f i k := Finset.mul_sum _ _ _
    _ ≤ ∑ i, spend w H i := Finset.sum_le_sum fun i _ => hl i

theorem even_gates {T H : Finset E} (ht : Connected edge (T ∪ H))
    (hb : Connected edge (Tᶜ ∪ H)) (hg : ∀ i, Mono T (gate i)) (ha : ∀ i t, Mono T (arms i t)) :
    48 ≤ ∑ e ∈ H, price e ∧ 24 ≤ ∑ e ∈ H, factorPrice e ∧
    105 ≤ ∑ e ∈ H, evenPrice e ∧ 7 ≤ H.card := by
  have h6 := joint_rank ht hb onto_six cover_six (fun b => ha b.1 b.2)
  have h4 : 4 ≤ ∑ i, ∑ t, pay H (arms i t) := by
    simp only [Fintype.sum_prod_type] at h6
    have hc : Fintype.card (I × Bool) = 6 := by decide
    omega
  have hm9 : ∀ u : I × Fin 3, Mono T (longLinks u) := by
    rintro ⟨i, j⟩
    fin_cases j
    · exact ha i false
    · exact ha i true
    · exact hg i
  have h9 := joint_rank ht hb onto_nine cover_nine hm9
  have h7 : 7 ≤ ∑ i, ∑ j, pay H (longLinks (i, j)) := by
    rw [Fintype.sum_prod_type] at h9
    have hc : Fintype.card (I × Fin 3) = 9 := by decide
    omega
  have hp : ∀ i, 12 * ∑ t, pay H (arms i t) ≤ spend price H i := by
    intro i
    simp [spend, price, arms, pay, Fin.sum_univ_succ, Fintype.sum_bool]
    omega
  have hf : ∀ i, 6 * ∑ t, pay H (arms i t) ≤ spend factorPrice H i := by
    intro i
    simp [spend, factorPrice, arms, pay, Fin.sum_univ_succ, Fintype.sum_bool]
    omega
  have he : ∀ i, 15 * ∑ j, pay H (longLinks (i, j)) ≤ spend evenPrice H i := by
    intro i
    simp [spend, evenPrice, longLinks, arms, gate, pay, Fin.sum_univ_succ]
    omega
  have h1 : ∀ i, 1 * ∑ j, pay H (longLinks (i, j)) ≤ spend (fun _ => 1) H i := by
    intro i
    simp [spend, longLinks, arms, gate, pay, Fin.sum_univ_succ]
    omega
  refine ⟨sum_scale H h4 hp, sum_scale H h4 hf, sum_scale H h7 he, ?_⟩
  simpa using sum_scale H h7 h1

#print axioms even_gates

end GateRing
