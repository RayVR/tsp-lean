import SubtourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The kernel of a positive moment matrix extends each linear equality by one degree.
At moment order `d+1`, this gives all equality tests through degree `2*d+1`.
-/

namespace FullOrder
open Finset Localizing SubtourSquares

section Kernel

variable {E : Type*} [DecidableEq E]

private theorem psd_fintype {k : ℕ} {m : Finset E → ℝ}
    (hpsd : PSD k m) {T : Type*} [Fintype T]
    (S : T → Finset E) (y : T → ℝ) (hS : ∀ i, (S i).card ≤ k) :
    0 ≤ ∑ i : T, ∑ j : T, y i * y j * m (S i ∪ S j) := by
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hfin := hpsd (Fin (Fintype.card T)) (S ∘ e.symm) (y ∘ e.symm) (fun i => hS (e.symm i))
  have hsum :
      (∑ i : Fin (Fintype.card T), ∑ j : Fin (Fintype.card T),
          y (e.symm i) * y (e.symm j) * m (S (e.symm i) ∪ S (e.symm j))) =
        ∑ i : T, ∑ j : T, y i * y j * m (S i ∪ S j) := by
    rw [Equiv.sum_comp e.symm (fun i => ∑ j : Fin (Fintype.card T),
      y i * y (e.symm j) * m (S i ∪ S (e.symm j)))]
    refine sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp e.symm (fun j => y i * y j * m (S i ∪ S j))
  simpa only [Function.comp_apply, hsum] using hfin

private theorem psd_kernel {k : ℕ} {m : Finset E → ℝ}
    (hpsd : PSD k m) {ι : Type*} [Fintype ι]
    (A : ι → Finset E) (α : ι → ℝ) (R : Finset E)
    (hA : ∀ a, (A a).card ≤ k) (hR : R.card ≤ k)
    (hzero : ∑ a : ι, ∑ b : ι, α a * α b * m (A a ∪ A b) = 0) :
    ∑ a : ι, α a * m (A a ∪ R) = 0 := by
  set B : ℝ := ∑ a : ι, α a * m (A a ∪ R)
  set C : ℝ := m R
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * B + C := by
    intro t
    let S : Option ι → Finset E := fun x => Option.casesOn x R A
    let c : Option ι → ℝ := fun x => Option.casesOn x 1 (fun a => t * α a)
    have hS : ∀ x : Option ι, (S x).card ≤ k := by
      rintro (_ | a)
      · exact hR
      · exact hA a
    have hnonneg := psd_fintype hpsd S c hS
    have hnone :
        (∑ y : Option ι, c none * c y * m (S none ∪ S y)) = C + t * B := by
      rw [Fintype.sum_option]
      simp only [S, c, union_idempotent, one_mul, C, B, mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [union_comm, mul_assoc]
    have hsome :
        (∑ a : ι, ∑ y : Option ι, c (some a) * c y * m (S (some a) ∪ S y)) = t * B := by
      have hsplit :
          (∑ a : ι, ∑ y : Option ι, c (some a) * c y * m (S (some a) ∪ S y)) =
            (∑ a : ι, c (some a) * c none * m (S (some a) ∪ S none)) +
              ∑ a : ι, ∑ b : ι, c (some a) * c (some b) * m (S (some a) ∪ S (some b)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ => Fintype.sum_option _
      rw [hsplit]
      have hfirst :
          (∑ a : ι, c (some a) * c none * m (S (some a) ∪ S none)) = t * B := by
        simp only [S, c, mul_one, B, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring
      have hsecond :
          (∑ a : ι, ∑ b : ι, c (some a) * c (some b) * m (S (some a) ∪ S (some b))) = 0 := by
        have hfac :
            (∑ a : ι, ∑ b : ι, c (some a) * c (some b) * m (S (some a) ∪ S (some b))) =
              (t * t) * ∑ a : ι, ∑ b : ι, α a * α b * m (A a ∪ A b) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          simp only [S, c]
          ring
        rw [hfac, hzero, mul_zero]
      rw [hfirst, hsecond, add_zero]
    rw [Fintype.sum_option, hnone, hsome] at hnonneg
    linarith
  by_contra hB
  have hlin := hquad ((-C - 1) / (2 * B))
  have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hB
  have hval : 2 * ((-C - 1) / (2 * B)) * B + C = -1 := by
    field_simp [h2B]
    ring
  linarith

private theorem exists_split {d : ℕ} (U : Finset E) (hU : U.card ≤ 2 * d + 1) :
    ∃ Q R : Finset E, Q ∪ R = U ∧ Q.card ≤ d ∧ R.card ≤ d + 1 := by
  by_cases h : U.card ≤ d + 1
  · exact ⟨∅, U, by simp, Nat.zero_le d, h⟩
  · have hdU : d ≤ U.card := by omega
    rcases exists_subset_card_eq hdU with ⟨Q, hQU, hQcard⟩
    refine ⟨Q, U \ Q, union_sdiff_of_subset hQU, hQcard.le, ?_⟩
    rw [card_sdiff hQU, hQcard]
    omega

private theorem extend_fixed {r : ℕ} {m : Finset E → ℝ} (h : PSD r m)
    (e : E) (Q R : Finset E) (hQ : Q.card < r) (hR : R.card ≤ r)
    (hf : m (insert e Q) = m Q) : m (insert e (Q ∪ R)) = m (Q ∪ R) := by
  let A : Bool → Finset E := fun b => if b then insert e Q else Q
  let α : Bool → ℝ := fun b => if b then -1 else 1
  have hA : ∀ b, (A b).card ≤ r := by
    rintro (_|_)
    · exact hQ.le
    · exact (card_insert_le _ _).trans hQ
  have hz : ∑ a, ∑ b, α a * α b * m (A a ∪ A b) = 0 := by
    simp [A,α,Fintype.sum_bool,insert_union,union_insert,hf]
  have hk := psd_kernel h A α R hA hR hz
  simp only [A,α,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,insert_union] at hk
  linarith

/-- A coordinate of value one is fixed in all moments through the maximum degree. -/
theorem fixed_full {r : ℕ} (hr : 1 ≤ r) {m : Finset E → ℝ} (h : PSD r m)
    {e : E} (hf : m {e} = m ∅) (U : Finset E) (hU : U.card ≤ 2*r-1) :
    m (insert e U) = m U := by
  obtain ⟨Q,R,rfl,hQ,hR⟩ := exists_split (d := r-1) U (by omega)
  have hq := extend_fixed h e ∅ Q hr (by omega) hf
  rw [empty_union] at hq
  exact extend_fixed h e Q R (by omega) (by omega) hq

end Kernel

section Equalities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry applies through degree `2 * d + 1` for `SubtourSOS d` when `1 ≤ d`. -/
theorem symm_full {d : ℕ} (hd : 1 ≤ d) {m : Finset (V × V) → ℝ} (h : SubtourSOS d m)
    (U : Finset (V × V)) (hU : U.card ≤ 2 * d + 1) (i j : V) :
    m (insert (i, j) U) = m (insert (j, i) U) := by
  rcases exists_split U hU with ⟨Q, R, hQR, hQ, hR⟩
  let A : Bool → Finset (V × V) := fun b => if b then insert (j, i) Q else insert (i, j) Q
  let α : Bool → ℝ := fun b => if b then -1 else 1
  have hA : ∀ b : Bool, (A b).card ≤ d + 1 := by
    intro b
    cases b <;> exact le_trans (card_insert_le _ Q) (by omega)
  have hzero : ∑ a : Bool, ∑ b : Bool, α a * α b * m (A a ∪ A b) = 0 := by
    refine sum_eq_zero fun a _ => ?_
    have hinner : ∑ b : Bool, α b * m (A a ∪ A b) = 0 := by
      have hQa : Q ⊆ A a := by
        cases a <;> exact subset_insert _ Q
      have hcard : (A a).card ≤ 2 * d := by
        have ha := hA a
        omega
      rw [Fintype.sum_bool]
      have h1 : A a ∪ insert (j, i) Q = insert (j, i) (A a) := by
        rw [union_insert, union_eq_left.mpr hQa]
      have h2 : A a ∪ insert (i, j) Q = insert (i, j) (A a) := by
        rw [union_insert, union_eq_left.mpr hQa]
      simp only [A, α, ↓reduceIte, Bool.false_eq_true, h1, h2]
      rw [h.symm (A a) hcard i j]
      ring
    have hfac :
        (∑ b : Bool, α a * α b * m (A a ∪ A b)) =
          α a * ∑ b : Bool, α b * m (A a ∪ A b) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      ring
    rw [hfac, hinner, mul_zero]
  have hpair := psd_kernel h.psd A α R hA hR hzero
  rw [Fintype.sum_bool] at hpair
  simp only [A, α, ↓reduceIte, Bool.false_eq_true, insert_union, hQR] at hpair
  linarith

/-- Diagonal moments equal zero through degree `2 * d + 1` for `SubtourSOS d`. -/
theorem diag_full {d : ℕ} {m : Finset (V × V) → ℝ} (h : SubtourSOS d m)
    (U : Finset (V × V)) (hU : U.card ≤ 2 * d + 1) (i : V) :
    m (insert (i, i) U) = 0 := by
  rcases exists_split U hU with ⟨Q, R, hQR, hQ, hR⟩
  let A : Unit → Finset (V × V) := fun _ => insert (i, i) Q
  let α : Unit → ℝ := fun _ => 1
  have hA : ∀ a : Unit, (A a).card ≤ d + 1 := fun _ =>
    le_trans (card_insert_le _ Q) (by omega)
  have hzero : ∑ a : Unit, ∑ b : Unit, α a * α b * m (A a ∪ A b) = 0 := by
    simp only [Fintype.sum_unique, A, α, one_mul, union_idempotent]
    exact h.diag Q (by omega) i
  have hpair := psd_kernel h.psd A α R hA hR hzero
  simpa only [Fintype.sum_unique, A, α, one_mul, insert_union, hQR] using hpair

/-- Each row sum equals two times the base moment through degree `2 * d + 1` for `SubtourSOS d` when `1 ≤ d`. -/
theorem row_sum_full {d : ℕ} (hd : 1 ≤ d) {m : Finset (V × V) → ℝ} (h : SubtourSOS d m)
    (U : Finset (V × V)) (hU : U.card ≤ 2 * d + 1) (i : V) :
    ∑ j : V, m (insert (i, j) U) = 2 * m U := by
  rcases exists_split U hU with ⟨Q, R, hQR, hQ, hR⟩
  let A : Option V → Finset (V × V) := fun x => Option.casesOn x Q (fun j => insert (i, j) Q)
  let α : Option V → ℝ := fun x => Option.casesOn x (-2) (fun _ => 1)
  have hA : ∀ x : Option V, (A x).card ≤ d + 1 := by
    rintro (_ | j)
    · exact Nat.le_succ_of_le hQ
    · exact le_trans (card_insert_le _ Q) (by omega)
  have hzero : ∑ a : Option V, ∑ b : Option V, α a * α b * m (A a ∪ A b) = 0 := by
    refine sum_eq_zero fun a _ => ?_
    have hinner : ∑ b : Option V, α b * m (A a ∪ A b) = 0 := by
      have hQa : Q ⊆ A a := by
        cases a
        · exact Subset.rfl
        · exact subset_insert _ Q
      have hcard : (A a).card ≤ 2 * d := by
        have ha := hA a
        omega
      rw [Fintype.sum_option]
      have hnone : A a ∪ Q = A a := union_eq_left.mpr hQa
      have hsome : ∀ j : V, A a ∪ insert (i, j) Q = insert (i, j) (A a) := fun j => by
        rw [union_insert, hnone]
      simp only [A, α, hnone, hsome, one_mul]
      rw [h.row_sum (A a) hcard i]
      ring
    have hfac :
        (∑ b : Option V, α a * α b * m (A a ∪ A b)) =
          α a * ∑ b : Option V, α b * m (A a ∪ A b) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      ring
    rw [hfac, hinner, mul_zero]
  have hpair := psd_kernel h.psd A α R hA hR hzero
  rw [Fintype.sum_option] at hpair
  simp only [A, α, hQR, insert_union, one_mul] at hpair
  linarith

end Equalities

#print axioms fixed_full
#print axioms symm_full
#print axioms diag_full
#print axioms row_sum_full

end FullOrder
