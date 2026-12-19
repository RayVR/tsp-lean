import RailSlots

/-!
# Port budgets for odd multiplicities

One group of three and copies of a group of six give each odd budget.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [DecidableEq I]

/-- Three-member and six-member witnesses combine into each odd port budget. -/
theorem port_budget_of_odd {k : ℕ} (hk : Odd k) (L : I → ℕ)
    (R : Equiv.Perm (I × Bool)) (i : I) (hLi : L i ≤ k)
    (a : Fin 3 → I → ℕ) (b : Fin 3 → I × Bool → ℕ)
    (hz : 1 ≤ (univ.filter fun j => a j i = 0).card)
    (ha : ∀ u, (∑ j, if a j u = 0 then 2 else a j u) ≤
      4 + if u = i then 2 else 0)
    (hb : ∀ p, (∑ j, b j p) ≤ 2)
    (he : ∀ j p, Even (a j p.1 + b j p + b j (R.symm p)))
    (hc : ∀ j (g : I × Bool → Bool),
      (∀ u, 0 < a j u → g (u, false) = g (u, true)) →
      (∀ p, 0 < b j p → g p = g (R p)) → ∀ p q, g p = g q)
    (a' : Fin 6 → I → ℕ) (b' : Fin 6 → I × Bool → ℕ)
    (hz' : 2 ≤ (univ.filter fun j => a' j i = 0).card)
    (ha' : ∀ u, (∑ j, if a' j u = 0 then 2 else a' j u) ≤ 8)
    (hb' : ∀ p, (∑ j, b' j p) ≤ 4)
    (he' : ∀ j p, Even (a' j p.1 + b' j p + b' j (R.symm p)))
    (hc' : ∀ j (g : I × Bool → Bool),
      (∀ u, 0 < a' j u → g (u, false) = g (u, true)) →
      (∀ p, 0 < b' j p → g p = g (R p)) → ∀ p q, g p = g q) :
    PortBudget L R k := by
  obtain ⟨d, rfl⟩ := hk
  let J := Fin 3 ⊕ (Fin d × Fin 6)
  let e : Fin (3 * (2 * d + 1)) ≃ J := Fintype.equivOfCardEq (by
    simp only [J, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]
    omega)
  let combine (f : Fin 3 → ℕ) (g : Fin 6 → ℕ) : J → ℕ :=
    Sum.elim f (fun q => g q.2)
  have sum_map_combine (F : ℕ → ℕ) (f : Fin 3 → ℕ) (g : Fin 6 → ℕ) :
      (∑ j, F (combine f g (e j))) = (∑ j, F (f j)) + d * ∑ j, F (g j) := by
    calc
      _ = ∑ q : J, F (combine f g q) := by
        simpa only using e.sum_comp (fun q => F (combine f g q))
      _ = _ := by
        simp only [J, combine, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        congr 1
  let A : Fin (3 * (2 * d + 1)) → I → ℕ := fun j u =>
    combine (fun q => a q u) (fun q => a' q u) (e j)
  let B : Fin (3 * (2 * d + 1)) → I × Bool → ℕ := fun j p =>
    combine (fun q => b q p) (fun q => b' q p) (e j)
  have zeros (u : I) : (univ.filter fun j => A j u = 0).card =
      (univ.filter fun j => a j u = 0).card +
        d * (univ.filter fun j => a' j u = 0).card := by
    rw [card_filter, card_filter, card_filter]
    simpa only [A] using sum_map_combine (fun n => if n = 0 then 1 else 0)
      (fun j => a j u) (fun j => a' j u)
  have full (u : I) : (∑ j, if A j u = 0 then 2 else A j u) =
      (∑ j, if a j u = 0 then 2 else a j u) +
        d * ∑ j, if a' j u = 0 then 2 else a' j u := by
    simpa only [A] using sum_map_combine (fun n => if n = 0 then 2 else n)
      (fun j => a j u) (fun j => a' j u)
  have caps (p : I × Bool) : (∑ j, B j p) =
      (∑ j, b j p) + d * ∑ j, b' j p := by
    simpa only [B] using sum_map_combine id (fun j => b j p) (fun j => b' j p)
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hui : u = i
    · subst u
      refine ⟨1, ?_, ?_⟩
      · rw [zeros]
        have hmul := Nat.mul_le_mul_left d hz'
        omega
      · rw [full]
        have h₁ := ha i
        have h₂ := ha' i
        have hmul := Nat.mul_le_mul_left d h₂
        simp only [ite_true] at h₁
        omega
    · refine ⟨0, by simp, ?_⟩
      rw [full]
      have h₁ := ha u
      have h₂ := ha' u
      have hmul := Nat.mul_le_mul_left d h₂
      simp only [hui, if_false] at h₁
      omega
  · intro p
    rw [caps]
    have h₁ := hb p
    have h₂ := hb' p
    have hmul := Nat.mul_le_mul_left d h₂
    omega
  · intro j p
    rcases hj : e j with q | q
    · simpa [A, B, combine, hj] using he q p
    · simpa [A, B, combine, hj] using he' q.2 p
  · intro j g hpath hcap p q
    rcases hj : e j with u | u
    · apply hc u g
      · intro z hzpos
        exact hpath z (by simpa [A, combine, hj] using hzpos)
      · intro z hzpos
        exact hcap z (by simpa [B, combine, hj] using hzpos)
    · apply hc' u.2 g
      · intro z hzpos
        exact hpath z (by simpa [A, combine, hj] using hzpos)
      · intro z hzpos
        exact hcap z (by simpa [B, combine, hj] using hzpos)

#print axioms port_budget_of_odd

end

end RailBridge.Subdivision
