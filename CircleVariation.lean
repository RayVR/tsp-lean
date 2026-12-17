import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
Capacity bounds on a Boolean-colored cycle.
-/

namespace DirectedGap

open Finset

/-- The capacity of edges with different colors at the endpoints. -/
def circle {r : ℕ} [NeZero r] (a : Fin r → ℕ) (x : Fin r → Bool) : ℕ :=
  ∑ i, if x i ≠ x (i + 1) then a i else 0

private theorem exists_entry {r : ℕ} [NeZero r] (x : Fin r → Bool) (s : Bool)
    (hs : ∃ i, x i = s) (he : ∃ i, x i ≠ s) :
    ∃ i, x i = s ∧ x (i + 1) ≠ s := by
  classical
  obtain ⟨j, hj⟩ := hs
  obtain ⟨k, hk⟩ := he
  let E : Finset (Fin r) := univ.filter fun q ↦ x (j + q) ≠ s
  have hE : E.Nonempty := by
    let q := k - j
    refine ⟨q, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa [q, add_sub_cancel_right] using hk
  let q := E.min' hE
  have hqE : q ∈ E := E.min'_mem hE
  have hq : x (j + q) ≠ s := (mem_filter.mp hqE).2
  have hqpos : 0 < q.val := by
    by_contra hn
    have hqzero : q = 0 := Fin.ext (Nat.eq_zero_of_not_pos hn)
    rw [hqzero] at hq
    exact hq (by simpa using hj)
  let p : Fin r := ⟨q.val - 1, by omega⟩
  have hpE : p ∉ E := by
    intro hp
    have hle := E.min'_le p hp
    change q.val ≤ p.val at hle
    dsimp only [p] at hle
    omega
  have hp : x (j + p) = s := by
    by_contra hn
    exact hpE (by simp [E, hn])
  refine ⟨j + p, hp, ?_⟩
  have hpq : p + 1 = q := by
    apply Fin.ext
    dsimp only [p]
    simp only [Fin.val_add, Fin.val_one]
    have hr2 : 1 < r := lt_of_le_of_lt (Nat.succ_le_iff.mpr hqpos) q.isLt
    have hone : (1 : Fin r).val = 1 := Nat.mod_eq_of_lt hr2
    have hsub : q.val - 1 + 1 = q.val :=
      Nat.sub_add_cancel (Nat.succ_le_iff.mpr hqpos)
    rw [hone, hsub, Nat.mod_eq_of_lt q.isLt]
  have hnext : (j + p) + 1 = j + q := by
    rw [add_assoc, hpq]
  rwa [hnext]

private theorem exists_exit {r : ℕ} [NeZero r] (x : Fin r → Bool) (s : Bool)
    (hs : ∃ i, x i = s) (he : ∃ i, x i ≠ s) :
    ∃ i, x i ≠ s ∧ x (i + 1) = s := by
  cases s with
  | false =>
      obtain ⟨i, hi, hn⟩ := exists_entry x true (by simpa using he) (by simpa using hs)
      exact ⟨i, by simpa using hi, by simpa using hn⟩
  | true =>
      obtain ⟨i, hi, hn⟩ := exists_entry x false (by simpa using he) (by simpa using hs)
      exact ⟨i, by simpa using hi, by simpa using hn⟩

private theorem two_terms_le_circle {r : ℕ} [NeZero r]
    (a : Fin r → ℕ) (x : Fin r → Bool) {j k : Fin r}
    (hjk : j ≠ k) (hj : x j ≠ x (j + 1)) (hk : x k ≠ x (k + 1)) :
    a j + a k ≤ circle a x := by
  unfold circle
  calc
    a j + a k =
        (if x j ≠ x (j + 1) then a j else 0) +
          (if x k ≠ x (k + 1) then a k else 0) := by simp [hj, hk]
    _ ≤ ∑ i, if x i ≠ x (i + 1) then a i else 0 :=
      add_le_sum (s := univ) (f := fun i ↦ if x i ≠ x (i + 1) then a i else 0)
        (fun i _ ↦ Nat.zero_le _) (mem_univ j) (mem_univ k) hjk

/-- Two different colors give a lower bound from two cycle edges. -/
theorem pair_le_circle {r : ℕ} [NeZero r] (_hr : 6 ≤ r)
    (a : Fin r → ℕ) (x : Fin r → Bool) (P : ℕ)
    (hx : ∃ j k, x j ≠ x k)
    (hp : ∀ j k, j ≠ k → P ≤ a j + a k) :
    P ≤ circle a x := by
  obtain ⟨u, v, huv⟩ := hx
  let s := x u
  have hs : ∃ i, x i = s := ⟨u, rfl⟩
  have he : ∃ i, x i ≠ s := ⟨v, huv.symm⟩
  obtain ⟨j, hj0, hj1⟩ := exists_entry x s hs he
  obtain ⟨k, hk0, hk1⟩ := exists_exit x s hs he
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hk0 hj0
  exact (hp j k hjk).trans (two_terms_le_circle a x hjk
    (by exact fun h ↦ hj1 (h ▸ hj0)) (by exact fun h ↦ hk0 (h ▸ hk1)))

/-- A change of color gives a lower bound of two times the target capacity. -/
theorem two_mul_le_circle_add {r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (a m : Fin r → ℕ) (x : Fin r → Bool) (T : ℕ)
    (hm : ∀ i, 2 ≤ m i) (hT : T ≤ 6)
    (hleft : ∀ i, T ≤ a (i - 1) + m i)
    (hright : ∀ i, T ≤ a i + m i)
    (hboth : ∀ i, 2 * T ≤ a (i - 1) + a i + m i)
    (s : Bool) (hne : ∃ i, x i ≠ s) :
    2 * T ≤ circle a x + ∑ i, if x i ≠ s then m i else 0 := by
  classical
  by_cases hall : ∀ i, x i ≠ s
  · have hmSum : 2 * r ≤ ∑ i, m i := by
      simpa only [card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul,
        Nat.mul_comm] using
        sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) ↦ hm i
    have hmass : 2 * T ≤ ∑ i, m i := by omega
    have hrewrite : (∑ i, if x i ≠ s then m i else 0) = ∑ i, m i := by
      apply sum_congr rfl
      intro i _
      simp [hall i]
    rw [hrewrite]
    exact hmass.trans (Nat.le_add_left _ _)
  · push_neg at hall
    obtain ⟨j, hj0, hj1⟩ := exists_entry x s hall hne
    obtain ⟨k, hk0, hk1⟩ := exists_exit x s hall hne
    have hjk : j ≠ k := by
      intro h
      subst k
      exact hk0 hj0
    let u := j + 1
    have hu : x u ≠ s := hj1
    have hju : u - 1 = j := by
      simp [u]
    have hcircle : a j + a k ≤ circle a x := two_terms_le_circle a x hjk
      (by exact fun h ↦ hj1 (h ▸ hj0)) (by exact fun h ↦ hk0 (h ▸ hk1))
    by_cases huk : u = k
    · subst k
      have hb := hboth u
      rw [hju] at hb
      have hmterm : m u ≤ ∑ i, if x i ≠ s then m i else 0 := by
        simpa [hu] using single_le_sum
          (s := univ) (f := fun i ↦ if x i ≠ s then m i else 0)
          (fun i _ ↦ Nat.zero_le _) (mem_univ u)
      omega
    · have hb1 := hleft u
      rw [hju] at hb1
      have hb2 := hright k
      have hmterms : m u + m k ≤ ∑ i, if x i ≠ s then m i else 0 := by
        calc
          m u + m k = (if x u ≠ s then m u else 0) +
              (if x k ≠ s then m k else 0) := by simp [hu, hk0]
          _ ≤ _ := add_le_sum (s := univ)
            (f := fun i ↦ if x i ≠ s then m i else 0)
            (fun i _ ↦ Nat.zero_le _) (mem_univ u) (mem_univ k) huk
      omega

#print axioms circle
#print axioms pair_le_circle
#print axioms two_mul_le_circle_add

end DirectedGap
