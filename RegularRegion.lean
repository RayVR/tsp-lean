import BipartiteExpansion
import GraphBoundary

/-!
# Degree and cuts of a complete bipartite region

Add one external vertex with one edge to each port. The result is a
complete bipartite graph with k vertices on each side.
-/

namespace RailBridge.Join

open Finset

noncomputable section

theorem region_degree {k : ℕ} (hk : 2 ≤ k) (f : Fin (k - 1) ⊕ Fin k → ℕ) :
    (∑ e, (f (bipartiteEdges (k - 1) k e).1 + f (bipartiteEdges (k - 1) k e).2)) +
        (∑ p : Fin k, f (.inr p)) = k * ∑ x, f x := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [bipartiteEdges, sum_add_distrib]
  rw [sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_add]

theorem region_cut {k : ℕ} (hk : 2 ≤ k) (f : Fin (k - 1) ⊕ Fin k → Bool)
    (hf : PathSubtour.Nonconstant f) (y : Bool) :
    k ≤ boundary (bipartiteEdges (k - 1) k) f + ∑ p : Fin k, jump (f (.inr p)) y := by
  simp only [boundary, Fintype.sum_prod_type, bipartiteEdges]
  by_cases h : ∃ i, f (.inl i) ≠ y
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (Nat.add_le_add_right
      (single_le_sum (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ i)) _)
    rw [← sum_add_distrib]
    calc
      k = ∑ _ : Fin k, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        unfold jump
        split_ifs <;> simp_all
  push_neg at h
  obtain ⟨p, hp⟩ : ∃ p, f (.inr p) ≠ y := by
    by_contra! he
    obtain ⟨u, v, huv⟩ := hf
    cases u <;> cases v <;> simp [h, he] at huv
  calc
    k = (∑ i : Fin (k - 1), jump (f (.inl i)) (f (.inr p))) + jump (f (.inr p)) y := by
      simp [jump, h, hp, Ne.symm hp]
      omega
    _ ≤ _ := Nat.add_le_add
      (sum_le_sum fun i _ => single_le_sum (f := fun j : Fin k => jump (f (.inl i)) (f (.inr j)))
        (fun _ _ => Nat.zero_le _) (mem_univ p))
      (single_le_sum (f := fun j : Fin k => jump (f (.inr j)) y)
        (fun _ _ => Nat.zero_le _) (mem_univ p))

#print axioms region_degree
#print axioms region_cut

end
end RailBridge.Join
