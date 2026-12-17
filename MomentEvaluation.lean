import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import MatchingFactorial

namespace MatchingFactorial
open Polynomial Finset

variable {E : Type*} [DecidableEq E]

/-- Expand a polynomial of the edge count into shifts by small edge sets. -/
private theorem expansion (F : Finset E) {d : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ d) :
    ∃ (T : Type) (i : Fintype T) (S : T → Finset E) (y : T → ℝ),
      (∀ j, (S j).card ≤ d) ∧
        ∀ (m : Finset E → ℝ) (A : Finset E),
          letI := i
          (aeval (countOp F) p) m A = ∑ j, y j * m (S j ∪ A) := by
  induction d generalizing p with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => ∅,fun _ => p.coeff 0,by simp,?_⟩
    intro m A
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]
    simp [aeval_C,Algebra.algebraMap_eq_smul_one]
  | succ d ih =>
    have hq : p.divX.natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [coeff_divX]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨T,i,S,y,hS,he⟩ := ih hq
    letI := i
    let f := (Fintype.equivFin F).symm
    let U := Unit ⊕ (Fin (Fintype.card F) × T)
    let W : U → Finset E := Sum.elim (fun _ => ∅) (fun e => insert (f e.1).val (S e.2))
    let z : U → ℝ := Sum.elim (fun _ => p.coeff 0) (fun e => y e.2)
    refine ⟨U,inferInstance,W,z,?_,?_⟩
    · rintro (_|⟨a,j⟩)
      · exact Nat.zero_le _
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ (hS j))
    intro m A
    have hedges (g : E → ℝ) :
        ∑ e ∈ F, g e = ∑ j, g (f j).val := by
      rw [Equiv.sum_comp f (fun j : F => g j.val)]
      exact (sum_attach F g).symm
    have ha : (aeval (countOp F) p) m A =
        ∑ e ∈ F, (aeval (countOp F) p.divX) m (insert e A) + p.coeff 0 * m A := by
      conv_lhs => rw [← p.X_mul_divX_add]
      rw [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
      rfl
    rw [ha,hedges,add_comm]
    simp only [U,W,z,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,
      Sum.elim_inl,Sum.elim_inr,empty_union,he,insert_union,union_insert]

/-- The degree bound gives a nonnegative moment for a square of an edge-count polynomial. -/
theorem square_nonneg {m : Finset E → ℝ} {d : ℕ} (hm : Localizing.PSD d m)
    (F : Finset E) {p : Polynomial ℝ} (hp : p.natDegree ≤ d) :
    0 ≤ polyMoment F (p^2) m ∅ := by
  obtain ⟨T,i,S,y,hS,he⟩ := expansion F hp
  letI := i
  rw [polyMoment,pow_two,map_mul,Module.End.mul_apply,he]
  simpa only [union_empty,he,mul_sum,mul_assoc,union_comm] using hm T S y hS

/-- Two squares with bounded degree give a nonnegative edge-count moment. -/
theorem sum_two_squares_nonneg {m : Finset E → ℝ} {d : ℕ} (hm : Localizing.PSD d m)
    (F : Finset E) {a b : Polynomial ℝ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    0 ≤ polyMoment F (a^2 + b^2) m ∅ := by
  rw [polyMoment,map_add]
  exact add_nonneg (square_nonneg hm F ha) (square_nonneg hm F hb)

#print axioms sum_two_squares_nonneg
end MatchingFactorial
