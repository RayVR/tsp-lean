import Localizing
import Mathlib.Tactic

/-!
# Positive Count Shifts

A squared polynomial of a scaled count operator preserves positive semidefiniteness.
-/

namespace DirectedGap

open Finset Polynomial

noncomputable section

variable {E : Type} [DecidableEq E]

/-- Insert one member of `T`, sum the results, and scale the sum by `a`. -/
def countOp (T : Finset E) (a : ℝ) : Module.End ℝ (Finset E → ℝ) where
  toFun y U := a * ∑ e ∈ T, y (insert e U)
  map_add' y z := by
    funext U
    simp only [Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c y := by
    funext U
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    ring

/-- The scaled count operator has its defining action. -/
theorem countOp_apply (T : Finset E) (a : ℝ) (y : Finset E → ℝ) (U : Finset E) :
    countOp T a y U = a * ∑ e ∈ T, y (insert e U) := rfl

/-- Expand a count polynomial into shifts by sets of bounded size. -/
private theorem expansion (T : Finset E) (a : ℝ) {m : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ m) :
    ∃ (I : Type) (inst : Fintype I) (S : I → Finset E) (c : I → ℝ),
      (∀ i, (S i).card ≤ m) ∧
        ∀ (y : Finset E → ℝ) (U : Finset E),
          letI := inst
          (aeval (countOp T a) p) y U = ∑ i, c i * y (S i ∪ U) := by
  induction m generalizing p with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => ∅,fun _ => p.coeff 0,by simp,?_⟩
    intro y U
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]
    simp [aeval_C,Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    have hq : p.divX.natDegree ≤ m := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [coeff_divX]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨I,inst,S,c,hS,heval⟩ := ih hq
    letI := inst
    let f := (Fintype.equivFin T).symm
    let J := Unit ⊕ (Fin (Fintype.card T) × I)
    let R : J → Finset E :=
      Sum.elim (fun _ => ∅) (fun q => insert (f q.1).val (S q.2))
    let z : J → ℝ := Sum.elim (fun _ => p.coeff 0) (fun q => a * c q.2)
    refine ⟨J,inferInstance,R,z,?_,?_⟩
    · rintro (_|⟨e,i⟩)
      · exact Nat.zero_le _
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ (hS i))
    intro y U
    have hsum (g : E → ℝ) : ∑ e ∈ T, g e = ∑ i, g (f i).val := by
      rw [Equiv.sum_comp f (fun i : T => g i.val)]
      exact (sum_attach T g).symm
    have hsplit : (aeval (countOp T a) p) y U =
        a * ∑ e ∈ T, (aeval (countOp T a) p.divX) y (insert e U) +
          p.coeff 0 * y U := by
      conv_lhs => rw [← p.X_mul_divX_add]
      rw [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hsplit,hsum,add_comm]
    simp only [J,R,z,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,
      Sum.elim_inl,Sum.elim_inr,empty_union,heval,insert_union,union_insert,mul_sum]
    ring

/-- A square of a count polynomial preserves `PSD` with the stated degree loss. -/
theorem count_poly_psd {r m : ℕ} {y : Finset E → ℝ}
    (T : Finset E) (a : ℝ) (p : Polynomial ℝ) (hp : p.natDegree ≤ m)
    (hy : Localizing.PSD (r+m) y) :
    Localizing.PSD r ((Polynomial.aeval (countOp T a) (p^2)) y) := by
  obtain ⟨I,inst,S,c,hS,heval⟩ := expansion T a hp
  letI := inst
  intro Q _ R z hR
  have hsize : ∀ q : Q × I, (R q.1 ∪ S q.2).card ≤ r + m := by
    intro q
    exact (card_union_le _ _).trans (Nat.add_le_add (hR q.1) (hS q.2))
  have hmain := hy (Q × I) (fun q => R q.1 ∪ S q.2)
    (fun q => z q.1 * c q.2) hsize
  have hmain' : 0 ≤ ∑ q : Q, ∑ i : I, ∑ q' : Q, ∑ j : I,
      (z q * c i) * (z q' * c j) * y ((R q ∪ S i) ∪ (R q' ∪ S j)) := by
    simpa only [Fintype.sum_prod_type] using hmain
  have horder :
      (∑ q : Q, ∑ q' : Q, ∑ i : I, ∑ j : I,
        z q * (z q' * (c i * (c j * y (S i ∪ (S j ∪ (R q ∪ R q'))))))) =
      ∑ q : Q, ∑ i : I, ∑ q' : Q, ∑ j : I,
        (z q * c i) * (z q' * c j) * y ((R q ∪ S i) ∪ (R q' ∪ S j)) := by
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro q' _
    apply sum_congr rfl
    intro j _
    have hu : S i ∪ (S j ∪ (R q ∪ R q')) =
        (R q ∪ S i) ∪ (R q' ∪ S j) := by
      ext e
      simp only [mem_union]
      tauto
    rw [hu]
    ring
  have hordered : 0 ≤ ∑ q : Q, ∑ q' : Q, ∑ i : I, ∑ j : I,
      z q * (z q' * (c i * (c j * y (S i ∪ (S j ∪ (R q ∪ R q')))))) := by
    rw [horder]
    exact hmain'
  rw [pow_two,map_mul,Module.End.mul_apply]
  simp_rw [heval]
  simpa only [Fintype.sum_prod_type,mul_sum,mul_assoc,union_assoc,union_left_comm,
    union_comm] using hordered

#print axioms count_poly_psd

end

end DirectedGap
