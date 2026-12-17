import SupportClosure

/-!
# Strict dual bounds for integer objectives

The constant offset cancels because each feasible point has
the same total number of edges. Thus the floor computation can
use natural coefficients even when some costs are negative.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem integral_support (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℤ) (B : ℤ) (L : List (Finset V)) (k q b : ℕ)
    (hk : 0 < k) (hd : Denominator k x) (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a d, (k : ℝ) * ((c a d : ℝ) + q) < (coeff L (fun _ => 0) b a d : ℝ))
    (ht : (rhs L (fun _ => 0) b : ℝ) < (k : ℝ) * ((B : ℝ) + q * (Fintype.card V : ℝ))) :
    objective (fun a d => (c a d : ℝ)) x ≤ (B : ℝ) - 1 := by
  have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
  have hq (a d : V) : (c a d : ℝ) + q ≤ ((coeff L (fun _ => 0) b a d / k : ℕ) : ℝ) := by
    have h : c a d + (q : ℤ) ≤ ((coeff L (fun _ => 0) b a d / k : ℕ) : ℤ) := by
      rw [Int.natCast_ediv,Int.le_ediv_iff_mul_le hk',mul_comm]
      exact_mod_cast (he a d).le
    simpa using (Int.cast_le (R := ℝ)).mpr h
  have hu : ((rhs L (fun _ => 0) b / k : ℕ) : ℤ) ≤ B + (q : ℤ) * Fintype.card V - 1 := by
    rw [Int.le_sub_one_iff,Int.natCast_ediv,Int.ediv_lt_iff_lt_mul hk',mul_comm]
    exact_mod_cast ht
  have hu' : ((rhs L (fun _ => 0) b / k : ℕ) : ℝ) ≤
      (B : ℝ) + (q : ℝ) * Fintype.card V - 1 := by simpa using (Int.cast_le (R := ℝ)).mpr hu
  have hh := (objective_mono hx hq).trans ((hd.proper hx hn hk L _ b hl).trans hu')
  rw [objective_add,objective_const hx] at hh
  linarith

#print axioms integral_support
end
end HalfCuts
