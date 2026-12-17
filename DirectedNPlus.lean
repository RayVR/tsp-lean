import DirectedSystems
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
A nonnegative moment functional that satisfies `DirectedSA t` also satisfies `t` rounds of the
Lovász–Schrijver `N_+` hierarchy for the directed tour relaxation.
The conditional second moments give a symmetric positive semidefinite matrix at each level.
-/

namespace DirectedGap

open Finset LiteralLifting SubtourSquares Matrix

noncomputable section

section Definition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Scaled `t`-round Lovász–Schrijver `N_+` predicate for the directed tour relaxation. -/
def NPlus : ℕ → ℝ → (V → V → ℝ) → Prop
  | 0, q, x =>
    ATbal q x ∧ (∀ u, (∑ v, x u v) = q) ∧ (∀ v, (∑ u, x u v) = q)
  | t + 1, q, x =>
    (ATbal q x ∧ (∀ u, (∑ v, x u v) = q) ∧ (∀ v, (∑ u, x u v) = q)) ∧
    ∃ M : Matrix (Option (V × V)) (Option (V × V)) ℝ,
      M.PosSemidef ∧
      (∀ i j, M i j = M j i) ∧
      M none none = q ∧
      (∀ u v, M none (some (u, v)) = x u v) ∧
      (∀ u v, M (some (u, v)) (some (u, v)) = x u v) ∧
      (∀ u v, NPlus t (x u v) (fun a b => M (some (u, v)) (some (a, b)))) ∧
      (∀ u v, NPlus t (q - x u v)
        (fun a b => x a b - M (some (u, v)) (some (a, b))))

end Definition

section Proof

variable {V Ω : Type}

private def optSet : Option (V × V) → Finset (V × V)
  | none => ∅
  | some e => {e}

private theorem card_optSet_le (i : Option (V × V)) : (optSet i).card ≤ 1 := by
  cases i <;> simp [optSet]

variable [DecidableEq V]

private def condMatrix (y : Finset (V × V) → ℝ) (U : Finset (V × V)) (N : List (V × V)) :
    Matrix (Option (V × V)) (Option (V × V)) ℝ :=
  Matrix.of fun i j => eval y (optSet i ∪ optSet j ∪ U) N

private theorem condMatrix_symm (y : Finset (V × V) → ℝ) (U : Finset (V × V)) (N : List (V × V))
    (i j : Option (V × V)) :
    condMatrix y U N i j = condMatrix y U N j i := by
  simp only [condMatrix, Matrix.of_apply, Finset.union_comm (optSet i) (optSet j)]

private theorem condMatrix_none_none (y : Finset (V × V) → ℝ)
    (U : Finset (V × V)) (N : List (V × V)) :
    condMatrix y U N none none = eval y U N := by
  simp [condMatrix, optSet]

private theorem condMatrix_none_some (y : Finset (V × V) → ℝ)
    (U : Finset (V × V)) (N : List (V × V)) (u v : V) :
    condMatrix y U N none (some (u, v)) = eval y (insert (u, v) U) N := by
  simp only [condMatrix, Matrix.of_apply, optSet]
  congr 1

private theorem condMatrix_some_self (y : Finset (V × V) → ℝ)
    (U : Finset (V × V)) (N : List (V × V)) (u v : V) :
    condMatrix y U N (some (u, v)) (some (u, v)) = eval y (insert (u, v) U) N := by
  simp only [condMatrix, Matrix.of_apply, optSet]
  congr 1
  ext e
  simp

private theorem condMatrix_some_some_comm (y : Finset (V × V) → ℝ)
    (U : Finset (V × V)) (N : List (V × V)) (u v a b : V) :
    condMatrix y U N (some (u, v)) (some (a, b)) =
      eval y (insert (a, b) (insert (u, v) U)) N := by
  simp only [condMatrix, Matrix.of_apply, optSet]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

private theorem condMatrix_some_some (y : Finset (V × V) → ℝ)
    (U : Finset (V × V)) (N : List (V × V)) (u v a b : V) :
    condMatrix y U N (some (u, v)) (some (a, b)) =
      eval y (insert (u, v) (insert (a, b) U)) N := by
  simp only [condMatrix, Matrix.of_apply, optSet]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

variable [Fintype V]

private theorem eval_hit_union (r : V → V) (A U : Finset (V × V)) (N : List (V × V)) :
    eval (pointMoments (hit r)) (A ∪ U) N =
      pointMoments (hit r) A * eval (pointMoments (hit r)) U N := by
  induction N generalizing U with
  | nil =>
    exact hit_union r A U
  | cons e N ih =>
    simp only [eval, ← Finset.union_insert]
    rw [ih U, ih (insert e U), mul_sub]

private theorem condMatrix_posSemidef (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f)
    {d : ℕ} {U : Finset (V × V)} {N : List (V × V)} (hdeg : U.card + N.length + 2 ≤ d) :
    (condMatrix (arcMoment R μ d) U N).PosSemidef := by
  have hHerm : (condMatrix (arcMoment R μ d) U N).IsHermitian := by
    ext i j
    simpa [conjTranspose_apply, star_trivial] using
      condMatrix_symm (arcMoment R μ d) U N j i
  refine ⟨hHerm, fun w => ?_⟩
  have hentry (i j : Option (V × V)) :
      condMatrix (arcMoment R μ d) U N i j =
        μ (fun s =>
          pointMoments (hit (R s)) (optSet i) *
            pointMoments (hit (R s)) (optSet j) *
            eval (pointMoments (hit (R s))) U N) := by
    have hcard : (optSet i ∪ optSet j ∪ U).card + N.length ≤ d := by
      have h1 := Finset.card_union_le (optSet i ∪ optSet j) U
      have h2 := Finset.card_union_le (optSet i) (optSet j)
      have hi := card_optSet_le i
      have hj := card_optSet_le j
      omega
    simp only [condMatrix, Matrix.of_apply]
    rw [eval_arcMoment R μ hcard]
    congr 1
    funext s
    rw [eval_hit_union, hit_union]
  have hquad :
      star w ⬝ᵥ condMatrix (arcMoment R μ d) U N *ᵥ w =
        μ (fun s =>
          eval (pointMoments (hit (R s))) U N *
            ((∑ i : Option (V × V), w i * pointMoments (hit (R s)) (optSet i)) *
              (∑ j : Option (V × V), w j * pointMoments (hit (R s)) (optSet j)))) := by
    calc star w ⬝ᵥ condMatrix (arcMoment R μ d) U N *ᵥ w
        = ∑ i, ∑ j, (w i * w j) * condMatrix (arcMoment R μ d) U N i j := by
            simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i, ∑ j, μ (fun s =>
            (w i * w j) *
              (pointMoments (hit (R s)) (optSet i) *
                pointMoments (hit (R s)) (optSet j) *
                eval (pointMoments (hit (R s))) U N)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hentry i j, ← smul_eq_mul, ← map_smul]
            rfl
      _ = ∑ i, μ (∑ j, fun s =>
            (w i * w j) *
              (pointMoments (hit (R s)) (optSet i) *
                pointMoments (hit (R s)) (optSet j) *
                eval (pointMoments (hit (R s))) U N)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← map_sum]
      _ = μ (∑ i, ∑ j, fun s =>
            (w i * w j) *
              (pointMoments (hit (R s)) (optSet i) *
                pointMoments (hit (R s)) (optSet j) *
                eval (pointMoments (hit (R s))) U N)) := by
            rw [← map_sum]
      _ = μ (fun s =>
            eval (pointMoments (hit (R s))) U N *
              ((∑ i : Option (V × V), w i * pointMoments (hit (R s)) (optSet i)) *
                (∑ j : Option (V × V), w j * pointMoments (hit (R s)) (optSet j)))) := by
            congr 1
            funext s
            simp only [Finset.sum_apply]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  rw [hquad]
  refine hpos _ fun s => ?_
  exact mul_nonneg (eval_hit_nonneg (R s) U N) (mul_self_nonneg _)

private theorem nplus_eval_of_sa (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) {t : ℕ}
    (hsa : DirectedSA t (arcMoment R μ (t + 1))) :
    ∀ k (U : Finset (V × V)) (N : List (V × V)),
      k + U.card + N.length ≤ t →
      NPlus k (eval (arcMoment R μ (t + 1)) U N)
        (fun u v => eval (arcMoment R μ (t + 1)) (insert (u, v) U) N) := by
  intro k
  induction k with
  | zero =>
    intro U N hbudget
    exact hsa.tests U N (by omega)
  | succ k ih =>
    intro U N hbudget
    refine ⟨hsa.tests U N (by omega), condMatrix (arcMoment R μ (t + 1)) U N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact condMatrix_posSemidef R μ hpos (by omega)
    · exact condMatrix_symm (arcMoment R μ (t + 1)) U N
    · exact condMatrix_none_none (arcMoment R μ (t + 1)) U N
    · intro u v
      exact condMatrix_none_some (arcMoment R μ (t + 1)) U N u v
    · intro u v
      exact condMatrix_some_self (arcMoment R μ (t + 1)) U N u v
    · intro u v
      have hcard := Finset.card_insert_le (u, v) U
      have hstep := ih (insert (u, v) U) N (by omega)
      convert hstep using 1
      funext a b
      exact condMatrix_some_some_comm (arcMoment R μ (t + 1)) U N u v a b
    · intro u v
      have hstep := ih U ((u, v) :: N) (by simp only [List.length_cons]; omega)
      convert hstep using 1
      funext a b
      rw [eval, condMatrix_some_some]

/-- A nonnegative moment functional that satisfies `DirectedSA t` also satisfies `NPlus t`. -/
theorem nplus_of_sa {V Ω : Type} [Fintype V] [DecidableEq V]
    (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) {t : ℕ}
    (hsa : DirectedSA t (arcMoment R μ (t+1))) :
    NPlus t 1 (fun u v => arcMoment R μ (t+1) {(u,v)}) := by
  have h := nplus_eval_of_sa R μ hpos hsa t ∅ [] (by simp)
  simpa [eval, hsa.normalized] using h

#print axioms nplus_of_sa

end Proof

end
end DirectedGap
