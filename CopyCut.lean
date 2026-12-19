import OddMatching

/-!
# Cut weight on vertex copies

Each vertex `v` has `m v` copies.
A subset `S` contains `x v` copies of each vertex `v`.
The cut weight of `S` uses only these numbers `x v` and the values `A v u`.
-/

namespace OddMatching
open Finset FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V]

theorem copy_cut (m : V → ℕ) (A : V → V → ℝ)
    (Y : (Σ v, Fin (m v)) → (Σ v, Fin (m v)) → ℝ)
    (ho : ∀ p q, p ≠ q → Y p q = A p.1 q.1)
    (S : Finset (Σ v, Fin (m v))) :
    ∃ x : V → ℕ, (∀ v, x v ≤ m v) ∧ (∑ v, x v) = S.card ∧
      cutWeight Y S = ∑ v, ∑ u, (x v : ℝ) * ((m u : ℝ) - x u) * A v u := by
  let f (v : V) : Finset (Fin (m v)) := univ.filter fun i => ⟨v, i⟩ ∈ S
  let x (v : V) : ℕ := (f v).card
  have hle (v : V) : x v ≤ m v := (card_le_univ (f v)).trans_eq (Fintype.card_fin (m v))
  refine ⟨x, hle, ?_, ?_⟩
  · calc
      ∑ v, x v = ∑ v, ∑ i : Fin (m v), if (⟨v, i⟩ : Σ v, Fin (m v)) ∈ S then 1 else 0 := by
        simp only [x, f, card_filter]
      _ = ∑ p : Σ v, Fin (m v), if p ∈ S then 1 else 0 := by rw [Fintype.sum_sigma]
      _ = S.card := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
  · have hcut : cutWeight Y S = ∑ p ∈ S, ∑ q ∈ Sᶜ, A p.1 q.1 := by
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ho p q ?_
      rintro rfl
      exact (mem_compl.mp hq) hp
    have hfc (u : V) :
        (univ.filter fun j : Fin (m u) => (⟨u, j⟩ : Σ v, Fin (m v)) ∈ Sᶜ) = (f u)ᶜ := by
      ext j
      simp [f]
    calc
      cutWeight Y S = ∑ p ∈ S, ∑ q ∈ Sᶜ, A p.1 q.1 := hcut
      _ = ∑ p : Σ v, Fin (m v), if p ∈ S then
            (∑ q : Σ u, Fin (m u), if q ∈ Sᶜ then A p.1 q.1 else 0) else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ v, ∑ i : Fin (m v), if (⟨v, i⟩ : Σ v, Fin (m v)) ∈ S then
            (∑ u, ∑ j : Fin (m u), if (⟨u, j⟩ : Σ v, Fin (m v)) ∈ Sᶜ then A v u else 0) else 0 := by
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
        split_ifs
        · exact Fintype.sum_sigma _
        · rfl
      _ = ∑ v, ∑ i : Fin (m v), if (⟨v, i⟩ : Σ v, Fin (m v)) ∈ S then
            (∑ u, ((m u : ℝ) - x u) * A v u) else 0 := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
        split_ifs
        · refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, hfc u, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
            Nat.cast_sub (hle u)]
        · rfl
      _ = ∑ v, (x v : ℝ) * ∑ u, ((m u : ℝ) - x u) * A v u := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = ∑ v, ∑ u, (x v : ℝ) * ((m u : ℝ) - x u) * A v u := by
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun u _ => (mul_assoc _ _ _).symm

#print axioms copy_cut

/-- A cut through a group has a minimum weight equal to the row sum at one copy. -/
theorem split_copy {V : Type} [Fintype V] [DecidableEq V] (m x : V → ℕ)
    (hx : ∀ i, x i ≤ m i) (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hp : ∀ i j, 0 ≤ A i j) (v : V) (hv : 0 < x v) (hv' : x v < m v) :
    (∑ u, (m u : ℝ) * A v u) - A v v ≤
      ∑ i, ∑ j, (x i : ℝ) * ((m j : ℝ) - x j) * A i j := by
  have hx1 : (1 : ℝ) ≤ x v := by exact_mod_cast hv
  have hxm1 : (x v : ℝ) + 1 ≤ m v := by exact_mod_cast hv'
  have hnn : ∀ i j, 0 ≤ (x i : ℝ) * ((m j : ℝ) - x j) * A i j := fun i j => by
    have hxm : (x j : ℝ) ≤ m j := Nat.cast_le.mpr (hx j)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxm)) (hp i j)
  have hrow : ∑ i, ∑ j, (x i : ℝ) * ((m j : ℝ) - x j) * A i j =
      (x v : ℝ) * ((m v : ℝ) - x v) * A v v +
        ∑ u ∈ univ.erase v, (x v : ℝ) * ((m u : ℝ) - x u) * A v u +
        ∑ i ∈ univ.erase v, ∑ j, (x i : ℝ) * ((m j : ℝ) - x j) * A i j := by
    rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ _ (mem_univ v), add_assoc]
  have hcol : ∑ u ∈ univ.erase v, (x u : ℝ) * ((m v : ℝ) - x v) * A u v ≤
      ∑ i ∈ univ.erase v, ∑ j, (x i : ℝ) * ((m j : ℝ) - x j) * A i j :=
    sum_le_sum fun i _ => single_le_sum (fun j _ => hnn i j) (mem_univ v)
  have hdiag : ((m v : ℝ) - 1) * A v v ≤ (x v : ℝ) * ((m v : ℝ) - x v) * A v v := by
    refine mul_le_mul_of_nonneg_right ?_ (hp v v)
    nlinarith
  have hoff : ∑ u ∈ univ.erase v, (m u : ℝ) * A v u ≤
      ∑ u ∈ univ.erase v, (x v : ℝ) * ((m u : ℝ) - x u) * A v u +
        ∑ u ∈ univ.erase v, (x u : ℝ) * ((m v : ℝ) - x v) * A u v := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have hxm : (x u : ℝ) ≤ m u := Nat.cast_le.mpr (hx u)
    have hxu : (0 : ℝ) ≤ x u := Nat.cast_nonneg _
    rw [hs u v]
    have hcoef : (m u : ℝ) ≤ (x v : ℝ) * ((m u : ℝ) - x u) + (x u : ℝ) * ((m v : ℝ) - x v) := by
      nlinarith
    have := mul_le_mul_of_nonneg_right hcoef (hp v u)
    linarith
  have hlhs : ∑ u, (m u : ℝ) * A v u =
      (m v : ℝ) * A v v + ∑ u ∈ univ.erase v, (m u : ℝ) * A v u :=
    (add_sum_erase univ (fun u => (m u : ℝ) * A v u) (mem_univ v)).symm
  linarith

#print axioms split_copy

end OddMatching
