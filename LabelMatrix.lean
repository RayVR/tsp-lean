import FirstPairs
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Separation of component labels

Each column gives one graph with a label in a field on each component.
Each row gives a linear combination of the label functions.
-/

namespace RailBridge
open Finset

variable {V E I J : Type} [Fintype I]
    {g : E → V × V} {S : I → Finset E} {A : J → I → ℝ}

/-- If all linear combinations are constant, each initial label is constant. -/
def Separates {K : Type} [Field K] (g : E → V × V) (S : I → Finset E) (A : J → I → K) : Prop :=
  ∀ f : I → V → K, (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
    (∀ j u v, (∑ i, A j i * f i u) = ∑ i, A j i * f i v) →
    ∀ i u v, f i u = f i v

end RailBridge

/-!
# Separation from first pairs

Strong induction on pair rank shows that each label agrees on all pairs of a connected set.
Each label is then constant on all vertices.
-/

namespace RailBridge
open Finset

open scoped Classical in
private theorem first_miss_of_ne {V E : Type} {g : E → V × V}
    {S : Finset E} {F : Finset (V × V)} {r : V × V → ℕ}
    {f : V → ℝ} {e : V × V}
    (hS : ∀ b ∈ S, f (g b).1 = f (g b).2)
    (hlow : ∀ d ∈ F, r d < r e → f d.1 = f d.2)
    (hne : f e.1 ≠ f e.2) :
    FirstMiss g S F r e := by
  let z : V → Bool := fun v => decide (f v = f e.1)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro b hb
    simp [z, hS b hb]
  · simp [z, Ne.symm hne]
  · intro d hd hdz
    by_contra hlt
    exact hdz (by simp [z, hlow d hd (Nat.lt_of_not_ge hlt)])

open scoped Classical in
private theorem eq_of_connected {V : Type} {F : Finset (V × V)}
    (hc : Connected id F) {f : V → ℝ}
    (hf : ∀ e ∈ F, f e.1 = f e.2) (u v : V) :
    f u = f v := by
  let z : V → Bool := fun x => decide (f x = f u)
  have hz : ∀ e ∈ F, z (id e).1 = z (id e).2 := by
    intro e he
    simp [z, hf e he]
  have huv := hc z hz u v
  exact (by simpa [z] using huv : f v = f u).symm

variable {V E I J : Type} [Fintype I]
    {g : E → V × V} {S : I → Finset E} {A : J → I → ℝ}

open scoped Classical in
/-- If each `FirstMiss` set in a connected set `F` has only the zero kernel vector of `A`,
then `A` separates the labels. -/
theorem separates_of_first (F : Finset (V × V)) (r : V × V → ℕ)
    (hc : Connected id F)
    (hi : ∀ e ∈ F, ∀ z : I → ℝ, (∀ i, ¬ FirstMiss g (S i) F r e → z i = 0) →
      (∀ j, (∑ i, A j i * z i) = 0) → ∀ i, z i = 0) :
    Separates g S A := by
  intro f hS hA
  have hF : ∀ n, ∀ e ∈ F, r e = n → ∀ i, f i e.1 = f i e.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he hr i
      have hz : ∀ i, f i e.1 - f i e.2 = 0 := by
        apply hi e he (fun i => f i e.1 - f i e.2)
        · intro k hnot
          by_contra hne
          exact hnot (first_miss_of_ne (hS k)
            (fun d hd hlt => ih (r d) (hr ▸ hlt) d hd rfl k)
            (sub_ne_zero.mp hne))
        · intro j
          simp_rw [mul_sub, sum_sub_distrib]
          exact sub_eq_zero.mpr (hA j e.1 e.2)
      exact sub_eq_zero.mp (hz i)
  intro i u v
  exact eq_of_connected hc (fun e he => hF (r e) e he rfl i) u v

#print axioms separates_of_first

end RailBridge

/-!
# Vandermonde columns for sparse vectors

Each index `i` has a different real number `x i`.
Row `j` has `(x i) ^ j.val` in column `i`.
If `M.card ≤ d`, `z i = 0` for all `i ∉ M`, and each row sum is `0`, then `z i = 0` for all `i`.
-/

namespace RailBridge
open Finset
variable {I : Type} [Fintype I]

/-- Give a matrix `A` with `d` rows.
If `M.card ≤ d`, `z i = 0` for all `i ∉ M`, and each row sum is `0`, then `z i = 0` for all `i`. -/
theorem sparse_columns (d : ℕ) :
    ∃ A : Fin d → I → ℝ, ∀ M : Finset I, M.card ≤ d →
      ∀ z : I → ℝ, (∀ i, i ∉ M → z i = 0) →
      (∀ j, (∑ i, A j i * z i) = 0) → ∀ i, z i = 0 := by
  classical
  let x : I → ℝ := fun i => ((Fintype.equivFin I i : ℕ) : ℝ)
  have hx : Function.Injective x :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective)
  refine ⟨fun j i => x i ^ j.val, fun M hM z hz hsum => ?_⟩
  let eM : Fin M.card ≃ ↥M := M.equivFin.symm
  let f : Fin M.card → ℝ := fun k => x (eM k).1
  let v : Fin M.card → ℝ := fun k => z (eM k).1
  have hf : Function.Injective f := hx.comp (Subtype.val_injective.comp eM.injective)
  have hfv : ∀ j : Fin M.card, (∑ k : Fin M.card, v k * f k ^ (j : ℕ)) = 0 := by
    intro j
    have h1 : (∑ k : Fin M.card, v k * f k ^ (j : ℕ)) =
        ∑ k : Fin M.card, x (eM k).1 ^ j.val * z (eM k).1 := by
      refine sum_congr rfl fun k _ => ?_
      exact mul_comm (v k) (f k ^ (j : ℕ))
    rw [h1, Equiv.sum_comp eM (fun u : ↥M => x u.1 ^ j.val * z u.1),
      sum_coe_sort M (fun i => x i ^ j.val * z i)]
    have hsub : (∑ i ∈ M, x i ^ j.val * z i) = ∑ i : I, x i ^ j.val * z i := by
      refine sum_subset (subset_univ M) fun i _ hi => ?_
      rw [hz i hi, mul_zero]
    rw [hsub]
    exact hsum (Fin.castLE hM j)
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hfv
  intro i
  by_cases hi : i ∈ M
  · have hk := congrFun hv (eM.symm ⟨i, hi⟩)
    simpa [v] using hk
  · exact hz i hi

#print axioms sparse_columns

end RailBridge

namespace RailBridge

open Finset
open scoped Classical

/-- A uniform ordered test with at most `d` misses gives a matrix with `d` rows. -/
theorem matrix_of_first {V E I : Type} [Fintype I]
    {g : E → V × V} {S : I → Finset E}
    (F : Finset (V × V)) (r : V × V → ℕ) (hc : Connected id F)
    (d : ℕ) (hmiss : ∀ e ∈ F, (univ.filter fun i => FirstMiss g (S i) F r e).card ≤ d) :
    ∃ A : Fin d → I → ℝ, Separates g S A := by
  obtain ⟨A, ha⟩ := sparse_columns (I := I) d
  refine ⟨A, separates_of_first F r hc ?_⟩
  intro e he z hz
  apply ha _ (hmiss e he) z
  intro i hi
  exact hz i fun hm => hi (mem_filter.mpr ⟨mem_univ _, hm⟩)

#print axioms matrix_of_first

end RailBridge
