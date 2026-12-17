import PermImageBound

namespace XorExpansion

open Finset

/-- The fraction of families that map all ports of `S` into `T` is at most `(|T| / n)^(3 * |S|)`. -/
theorem independent_ports {n : ℕ} [NeZero n]
    (S : Finset (Fin 16 × Fin n)) (T : Finset (Fin 3 × Fin n)) :
    (((univ : Finset ((Fin 3 × Fin 16) → Equiv.Perm (Fin n))).filter
      (fun P => ∀ i ∈ S, ∀ t : Fin 3, (t,P (t,i.1) i.2) ∈ T)).card : ℝ) ≤
    (Fintype.card ((Fin 3 × Fin 16) → Equiv.Perm (Fin n)) : ℝ) *
      ((T.card : ℝ)/(n:ℝ))^(3*S.card) := by
  let A : Fin 16 → Finset (Fin n) := fun a => univ.filter (fun j => (a, j) ∈ S)
  let B : Fin 3 → Finset (Fin n) := fun t => univ.filter (fun j => (t, j) ∈ T)
  let G : Fin 3 × Fin 16 → Finset (Equiv.Perm (Fin n)) :=
    fun k => univ.filter (fun p => ∀ j ∈ A k.2, p j ∈ B k.1)
  have hfilter :
      (univ : Finset ((Fin 3 × Fin 16) → Equiv.Perm (Fin n))).filter
        (fun P => ∀ i ∈ S, ∀ t : Fin 3, (t, P (t, i.1) i.2) ∈ T) =
      Fintype.piFinset G := by
    ext P
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, G, A, B]
    constructor
    · intro h k j hj
      exact h (k.2, j) hj k.1
    · intro h i hi t
      exact h (t, i.1) i.2 hi
  have hcard :
      (((univ : Finset ((Fin 3 × Fin 16) → Equiv.Perm (Fin n))).filter
        (fun P => ∀ i ∈ S, ∀ t : Fin 3, (t, P (t, i.1) i.2) ∈ T)).card : ℝ) =
      ∏ k : Fin 3 × Fin 16, ((G k).card : ℝ) := by
    rw [hfilter, Fintype.card_piFinset, Nat.cast_prod]
  have hB : ∀ t : Fin 3, (B t).card ≤ T.card := by
    intro t
    refine Finset.card_le_card_of_injOn (fun j => (t, j)) ?_ ?_
    · intro j hj
      simpa [B] using hj
    · intro j₁ _ j₂ _ hEq
      exact (Prod.mk.inj hEq).2
  have hcoord :
      ∀ k : Fin 3 × Fin 16,
        ((G k).card : ℝ) ≤
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((T.card : ℝ) / (n : ℝ)) ^ (A k.2).card := by
    intro k
    have hperm := perm_image_bound (X := Fin n) (A k.2) (B k.1)
    rw [Fintype.card_fin] at hperm
    have hdiv : ((B k.1).card : ℝ) / (n : ℝ) ≤ (T.card : ℝ) / (n : ℝ) := by
      gcongr
      exact hB k.1
    have hpow :
        (((B k.1).card : ℝ) / (n : ℝ)) ^ (A k.2).card ≤
          ((T.card : ℝ) / (n : ℝ)) ^ (A k.2).card := by
      exact pow_le_pow_left₀ (by positivity) hdiv _
    calc
      ((G k).card : ℝ)
          ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (((B k.1).card : ℝ) / (n : ℝ)) ^ (A k.2).card := by
            convert hperm using 3
            ext p
            simp [G]
      _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ((T.card : ℝ) / (n : ℝ)) ^ (A k.2).card := by
            gcongr
  have hsumA : ∑ a : Fin 16, (A a).card = S.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_univ, true_and, A, mem_filter] at hx
      exact hx
    · intro x₁ _ x₂ _ hEq
      rcases x₁ with ⟨a₁, j₁⟩
      rcases x₂ with ⟨a₂, j₂⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rfl
    · intro i hi
      refine ⟨⟨i.1, i.2⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_univ, true_and, A, mem_filter]
      exact hi
  have hsum : ∑ k : Fin 3 × Fin 16, (A k.2).card = 3 * S.card := by
    rw [Fintype.sum_prod_type]
    simp [hsumA]
  have hfun_card :
      ∏ _k : Fin 3 × Fin 16, (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        (Fintype.card ((Fin 3 × Fin 16) → Equiv.Perm (Fin n)) : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [hcard]
  calc
    ∏ k : Fin 3 × Fin 16, ((G k).card : ℝ)
        ≤ ∏ k : Fin 3 × Fin 16,
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ((T.card : ℝ) / (n : ℝ)) ^ (A k.2).card) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro k _
            exact Nat.cast_nonneg _
          · intro k _
            exact hcoord k
    _ = (∏ _k : Fin 3 × Fin 16, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          (∏ k : Fin 3 × Fin 16, ((T.card : ℝ) / (n : ℝ)) ^ (A k.2).card) := by
          rw [Finset.prod_mul_distrib]
    _ = (Fintype.card ((Fin 3 × Fin 16) → Equiv.Perm (Fin n)) : ℝ) *
          ((T.card : ℝ) / (n : ℝ)) ^ (3 * S.card) := by
          rw [hfun_card, Finset.prod_pow_eq_pow_sum, hsum]

#print axioms independent_ports

end XorExpansion
