import FactorBits

/-!
# Cuts of a factor of degree two

If a cut respects one factor, all its edges come from the other
factor. Thus it has at most two edges for each label on each side.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Count each selected endpoint at its own port. -/
theorem sum_ports {M : Type} [AddCommMonoid M] (C : Equiv.Perm (I × Bool))
    (S : Finset (I × Bool)) (f : I × Bool → M) :
    (∑ j ∈ S, (f j + f (C j))) = ∑ j, portDegree C S j • f j := by
  have he (g : I × Bool → M) :
      (∑ j ∈ S, g j) = ∑ j, if j ∈ S then g j else 0 := by
    rw [← sum_filter]
    simp
  have hs : (∑ j ∈ S, f (C j)) = ∑ j, if C.symm j ∈ S then f j else 0 := by
    rw [he, ← Equiv.sum_comp C (fun j => if C.symm j ∈ S then f j else 0)]
    simp
  rw [sum_add_distrib, hs, he, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [portDegree, add_smul, ite_smul, one_smul, zero_smul]

theorem factor_parity (C : Equiv.Perm (I × Bool)) (S : Finset (I × Bool)) (D : Finset I)
    (ho : ∀ j, (portDegree C S j : ZMod 2) = if j.1 ∈ D then 0 else 1)
    (f : I × Bool → ZMod 2) :
    (∑ j ∈ S, (f j + f (C j))) = ∑ i ∈ Dᶜ, (f (i, false) + f (i, true)) := by
  rw [sum_ports, Fintype.sum_prod_type, compl_eq_univ_sdiff, sdiff_eq_filter, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, nsmul_eq_mul, nsmul_eq_mul, ho, ho]
  by_cases hi : i ∈ D <;> simp [hi, add_comm]

theorem factor_count (C : Equiv.Perm (I × Bool)) (S : Finset (I × Bool))
    (hs : ∀ i, portDegree C S (i, false) + portDegree C S (i, true) = 2)
    (f : I → ℕ) :
    (∑ j ∈ S, (f j.1 + f (C j).1)) = 2 * ∑ i, f i := by
  rw [sum_ports C S (fun j => f j.1), Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, smul_eq_mul, smul_eq_mul, ← add_mul, add_comm, hs]

/-- All edges across a cut of full components belong to the complementary factor. -/
theorem factor_cut (C : Equiv.Perm (I × Bool)) (S : Finset (I × Bool))
    (hs : ∀ i, portDegree C Sᶜ (i, false) + portDegree C Sᶜ (i, true) = 2)
    (g : I → Bool) (hg : ∀ j ∈ S, g j.1 = g (C j).1) (b : Bool) :
    (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
      2 * (univ.filter fun i => g i = b).card := by
  let f : I → ℕ := fun i => if g i = b then 1 else 0
  have hsum : ∑ i, f i = (univ.filter fun i => g i = b).card := by
    simp only [f, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  let K := univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1
  have hsub : K ⊆ Sᶜ := by
    intro j hj
    exact mem_compl.mpr (fun h => (mem_filter.mp hj).2 (hg j h))
  calc
    K.card = ∑ j ∈ K, (f j.1 + f (C j).1) := by
      have hone (j : I × Bool) (hj : j ∈ K) : f j.1 + f (C j).1 = 1 := by
        have hne := (mem_filter.mp hj).2
        cases hx : g j.1 <;> cases hy : g (C j).1 <;> cases b <;> simp_all [f]
      rw [sum_congr rfl hone]
      simp
    _ ≤ ∑ j ∈ Sᶜ, (f j.1 + f (C j).1) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [factor_count C Sᶜ hs, hsum]

#print axioms factor_parity
#print axioms factor_cut

end
end RailBridge
