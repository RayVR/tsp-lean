import OmissionHall
import TripleParityJoin
import RotationCuts

/-!
# Simultaneous parity correction on cycles of length at most five

Each row specifies an even set of terminals. If each terminal occurs
an even number of times, the mean load is at most one on each edge.
The number of rows stays the same.
-/

namespace RailBridge.Join

open Finset

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    {C : Equiv.Perm V}

private theorem complement_bits (D : Finset V) (u v : V) :
    (if u ∈ Dᶜ then 1 else 0 : ZMod 2) + (if v ∈ Dᶜ then 1 else 0) =
      (if u ∈ D then 1 else 0) + (if v ∈ D then 1 else 0) := by
  simp only [mem_compl]
  split_ifs <;> decide

private theorem short_boundary
    (hc : ∀ f : V → Bool, (∀ i, f i = f (C i)) → ∀ i j, f i = f j)
    (hn : Fintype.card V ≤ 5) (z : V → ZMod 2) (hz : ∑ v, z v = 0) :
    ∃ D : Finset V, D.card ≤ 2 ∧ ∀ v,
      (if v ∈ D then 1 else 0 : ZMod 2) +
        (if C.symm v ∈ D then 1 else 0) = z v := by
  obtain ⟨A,ha⟩ := subset_parity_exists (fun i => (i,C i)) hc
    (fun f => ∑ v, z v * f v)
    (by intros; simp [mul_add,sum_add_distrib]) (by simpa using hz)
  have h (v) : (if v ∈ A then 1 else 0 : ZMod 2) +
      (if C.symm v ∈ A then 1 else 0) = z v := by
    have h := ha (fun i => if i = v then 1 else 0)
    simpa only [sum_add_distrib,Equiv.apply_eq_iff_eq_symm_apply,
      sum_ite_eq',mul_ite,mul_one,mul_zero,mem_univ,if_true] using h
  by_cases hs : A.card ≤ 2
  · exact ⟨A,hs,h⟩
  refine ⟨Aᶜ,by rw [card_compl]; omega,fun v => ?_⟩
  exact (complement_bits A v _).trans (h v)

omit [Fintype V] [DecidableEq J] in
private theorem zero_columns (z : J → V → ZMod 2)
    (ht : ∀ i, ∑ j, z j i = 0)
    (hc : ∀ f : V → Bool, (∀ i, f i = f (C i)) → ∀ i j, f i = f j)
    (D : J → Finset V) (hd : ∀ j v,
      (if v ∈ D j then 1 else 0 : ZMod 2) +
        (if C.symm v ∈ D j then 1 else 0) = z j v) (q : V) :
    ∀ i, Even (univ.filter fun j => i ∈ D j).card ↔
      Even (univ.filter fun j => q ∈ D j).card := by
  let a (v : V) := ((univ.filter fun j => v ∈ D j).card : ZMod 2)
  have ha (i) : a i = a (C i) := by
    have he := ht (C i)
    simp_rw [← hd, Equiv.symm_apply_apply] at he
    rw [sum_add_distrib,sum_boole,sum_boole] at he
    exact (show ∀ x y : ZMod 2, x + y = 0 → y = x by decide) _ _ he
  intro i
  have hh := hc (fun v => decide (a v = 0)) (fun v => by dsimp only; rw [ha v]) i q
  simpa only [decide_eq_decide,a,ZMod.natCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd] using hh


private theorem parity_rows (z : J → V → ZMod 2)
    (ht : ∀ i, ∑ j, z j i = 0)
    (hc : ∀ f : V → Bool, (∀ i, f i = f (C i)) → ∀ i j, f i = f j)
    (hn : Fintype.card V ≤ 5) (hz : ∀ j, ∑ v, z j v = 0) :
    ∃ D : J → Finset V, (∀ j v,
        (if v ∈ D j then 1 else 0 : ZMod 2) +
          (if C.symm v ∈ D j then 1 else 0) = z j v) ∧
      ∃ x : J → V → ℕ, (∀ j i, Even (x j i) ↔ i ∈ D j) ∧
        (∀ j i q, x j i = 0 → x j q = 0 → i = q) ∧ ∀ i, ∑ j, x j i ≤ Fintype.card J := by
  choose D hs hd using fun j => short_boundary hc hn (z j) (hz j)
  by_cases h : ∀ j, (D j).card ≤ 1
  · refine ⟨D,hd,fun j i => if i ∈ D j then 0 else 1,fun j i => ?_,?_,fun i => ?_⟩
    · by_cases hi : i ∈ D j <;> simp [hi]
    · intro j i q hi hq
      exact card_le_one.mp (h j) i (by simpa using hi) q (by simpa using hq)
    · simpa using sum_le_sum (s := univ) (fun j _ => show
        (if i ∈ D j then 0 else 1) ≤ (1 : ℕ) by split <;> decide)
  by_cases he : ∀ i, Even (univ.filter fun j => i ∈ D j).card
  · exact ⟨D,hd,small_omissions D he ∅ (by simp) (by simpa using hs)⟩
  obtain ⟨r,hr⟩ := not_forall.mp h
  obtain ⟨q,hq⟩ := not_forall.mp he
  let B (j : J) := if j = r then (D j)ᶜ else D j
  have hb j v : (if v ∈ B j then 1 else 0 : ZMod 2) +
      (if C.symm v ∈ B j then 1 else 0) = z j v := by
    by_cases hj : j = r
    · simpa only [B,if_pos hj] using (complement_bits (D j) v _).trans (hd j v)
    simpa only [B,if_neg hj] using hd j v
  have hq' : Even (univ.filter fun j => q ∈ B j).card := by
    rw [card_filter,← sum_erase_add _ _ (mem_univ r)] at hq ⊢
    have ha : (∑ j ∈ univ.erase r, if q ∈ B j then 1 else (0 : ℕ)) =
        ∑ j ∈ univ.erase r, if q ∈ D j then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      simp only [B,if_neg (mem_erase.mp hj).1]
    rw [ha]
    simp only [Nat.even_iff, B, if_true, mem_compl] at hq ⊢
    by_cases hd : q ∈ D r <;> simp only [hd,not_true,not_false_eq_true,if_true,if_false] at hq ⊢ <;> omega
  have he' i := (zero_columns z ht hc B hb q i).mpr hq'
  refine ⟨B,hb,small_omissions B he' {r} (by simp) ?_⟩
  intro j
  by_cases hj : j = r
  · subst j
    simp only [B,if_true,card_compl,mem_singleton]
    omega
  simpa [B,hj] using hs j

/-- The edge from i to C i has load x j i in row j.
The prescribed parities can differ between rows. -/
theorem short_cycle_loads
    (hc : ∀ f : V → Bool, (∀ i, f i = f (C i)) → ∀ i j, f i = f j)
    (hn : Fintype.card V ≤ 5) (z : J → V → ZMod 2)
    (hz : ∀ j, ∑ v, z j v = 0) (ht : ∀ v, ∑ j, z j v = 0) :
    ∃ x : J → V → ℕ, (∀ i, ∑ j, x j i ≤ Fintype.card J) ∧
      (∀ j i, (x j i : ZMod 2) + x j (C.symm i) = z j i) ∧
      ∀ j, Connected (fun i => (i,C i)) (univ.filter fun i => 0 < x j i) := by
  obtain ⟨D,hd,x,hx,ho,hb⟩ := parity_rows z ht hc hn hz
  refine ⟨x,hb,fun j i => ?_,fun j f hf => hc f fun i => ?_⟩
  · have hbit (v) : (x j v : ZMod 2) + (if v ∈ D j then 1 else 0) = 1 := by
      have hv : (x j v : ZMod 2) = 0 ↔ v ∈ D j := by
        rw [ZMod.natCast_zmod_eq_zero_iff_dvd,← even_iff_two_dvd,hx]
      by_cases ha : v ∈ D j
      · simp [ha,hv.mpr ha]
      rw [if_neg ha,add_zero]
      exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ (mt hv.mp ha)
    rw [← hd]
    exact (show ∀ a b c d : ZMod 2, a + c = 1 → b + d = 1 → a + b = c + d by decide)
      _ _ _ _ (hbit i) (hbit _)
  · by_contra he
    have hz v (hv : f v ≠ f (C v)) : x j v = 0 :=
      Nat.eq_zero_of_not_pos fun h => hv (hf v (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨q,hq,hq'⟩ := permutation_changes C f he
    exact hq (ho j i q (hz i he) (hz q hq'))

#print axioms short_cycle_loads

end RailBridge.Join
