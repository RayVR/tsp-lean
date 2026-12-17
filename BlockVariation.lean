import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Color Change Limits

These limits add the capacity at each slot with different adjacent colors.
-/

namespace DirectedGap

open Finset

/-- The sum of capacities at slots with different adjacent colors. -/
def travel {r : ℕ} (a : Fin (r + 1) → ℕ) (s t : Bool) (x : Fin r → Bool) : ℕ :=
  ∑ j, if (Fin.cons s x : Fin (r + 1) → Bool) j ≠
      (Fin.snoc x t : Fin (r + 1) → Bool) j then a j else 0

private theorem exists_change {r : ℕ} {s t : Bool} (x : Fin r → Bool) (hst : s ≠ t) :
    ∃ j : Fin (r + 1),
      (Fin.cons s x : Fin (r + 1) → Bool) j ≠
        (Fin.snoc x t : Fin (r + 1) → Bool) j := by
  induction r generalizing s with
  | zero =>
      refine ⟨0, ?_⟩
      simpa using hst
  | succ r ih =>
      have hsnoc :
          (Fin.cons (x 0) (Fin.snoc (Fin.tail x) t) : Fin (r + 2) → Bool) =
            (Fin.snoc x t : Fin (r + 2) → Bool) := by
        rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
      by_cases hs : s = x 0
      · have hxt : x 0 ≠ t := fun h => hst (hs.trans h)
        obtain ⟨j, hj⟩ := ih (s := x 0) (Fin.tail x) hxt
        refine ⟨j.succ, ?_⟩
        rw [← hsnoc]
        simpa using hj
      · refine ⟨0, ?_⟩
        rw [← hsnoc]
        simpa using hs

private def bad {r : ℕ} (s : Bool) (x : Fin r → Bool) : Finset (Fin r) :=
  univ.filter (fun i => x i ≠ s)

private theorem bad_nonempty {r : ℕ} {s : Bool} {x : Fin r → Bool}
    (h : ∃ i, x i ≠ s) : (bad s x).Nonempty := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

private theorem min_left_change {r : ℕ} (s : Bool) (x : Fin r → Bool)
    (hB : (bad s x).Nonempty) :
    (Fin.cons s x : Fin (r + 1) → Bool) ((bad s x).min' hB).castSucc ≠
      (Fin.snoc x s : Fin (r + 1) → Bool) ((bad s x).min' hB).castSucc := by
  let i := (bad s x).min' hB
  have hiBad : x i ≠ s := (mem_filter.mp (min'_mem (bad s x) hB)).2
  have hleft : (Fin.cons s x : Fin (r + 1) → Bool) i.castSucc = s := by
    by_cases h0 : i.val = 0
    · have hi0 : i.castSucc = 0 := Fin.ext h0
      simp [hi0]
    · let j : Fin r := ⟨i.val - 1, by omega⟩
      have hji : j < i := by
        rw [Fin.lt_iff_val_lt_val]
        dsimp [j]
        omega
      have hjgood : x j = s := by
        by_contra hj
        have hjmem : j ∈ bad s x := mem_filter.mpr ⟨mem_univ _, hj⟩
        exact (not_le_of_gt hji) (min'_le (bad s x) j hjmem)
      have hij : i.castSucc = j.succ := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [hij, Fin.cons_succ, hjgood]
  rw [Fin.snoc_castSucc, hleft]
  exact fun h => hiBad h.symm

private theorem max_right_change {r : ℕ} (s : Bool) (x : Fin r → Bool)
    (hB : (bad s x).Nonempty) :
    (Fin.cons s x : Fin (r + 1) → Bool) ((bad s x).max' hB).succ ≠
      (Fin.snoc x s : Fin (r + 1) → Bool) ((bad s x).max' hB).succ := by
  let k := (bad s x).max' hB
  have hkBad : x k ≠ s := (mem_filter.mp (max'_mem (bad s x) hB)).2
  have hright : (Fin.snoc x s : Fin (r + 1) → Bool) k.succ = s := by
    by_cases hlast : k.val + 1 = r
    · have hklast : k.succ = Fin.last r := Fin.ext hlast
      simp [hklast]
    · have hklt : k.val + 1 < r := by omega
      let j : Fin r := ⟨k.val + 1, hklt⟩
      have hkj : k < j := by
        rw [Fin.lt_iff_val_lt_val]
        simp [j]
      have hjgood : x j = s := by
        by_contra hj
        have hjmem : j ∈ bad s x := mem_filter.mpr ⟨mem_univ _, hj⟩
        exact (not_le_of_gt hkj) (le_max' (bad s x) j hjmem)
      have hkj' : k.succ = j.castSucc := Fin.ext rfl
      rw [hkj', Fin.snoc_castSucc, hjgood]
  rw [Fin.cons_succ, hright]
  exact hkBad

private theorem two_changes_ne {r : ℕ} (s : Bool) (x : Fin r → Bool)
    (hB : (bad s x).Nonempty) :
    ((bad s x).min' hB).castSucc ≠ ((bad s x).max' hB).succ := by
  intro h
  have hle := min'_le (bad s x) ((bad s x).max' hB) (max'_mem (bad s x) hB)
  have hval := congrArg Fin.val h
  change ((bad s x).min' hB).val = ((bad s x).max' hB).val + 1 at hval
  rw [Fin.le_iff_val_le_val] at hle
  omega

private theorem two_terms_le_travel {r : ℕ} (a : Fin (r + 1) → ℕ)
    (s t : Bool) (x : Fin r → Bool) {j k : Fin (r + 1)} (hjk : j ≠ k)
    (hj : (Fin.cons s x : Fin (r + 1) → Bool) j ≠
      (Fin.snoc x t : Fin (r + 1) → Bool) j)
    (hk : (Fin.cons s x : Fin (r + 1) → Bool) k ≠
      (Fin.snoc x t : Fin (r + 1) → Bool) k) :
    a j + a k ≤ travel a s t x := by
  let f := fun q : Fin (r + 1) =>
    if (Fin.cons s x : Fin (r + 1) → Bool) q ≠
      (Fin.snoc x t : Fin (r + 1) → Bool) q then a q else 0
  calc
    a j + a k = ∑ q ∈ {j, k}, f q := by simp [f, hj, hk, hjk]
    _ ≤ ∑ q ∈ univ, f q := sum_le_sum_of_subset (by simp)
    _ = travel a s t x := by simp [travel, f]

private theorem one_bad_weight_le {r : ℕ} (m : Fin r → ℕ) (s : Bool)
    (x : Fin r → Bool) {i : Fin r} (hi : x i ≠ s) :
    m i ≤ ∑ j, if x j ≠ s then m j else 0 := by
  calc
    m i = (if x i ≠ s then m i else 0) := by simp [hi]
    _ ≤ ∑ j ∈ univ, if x j ≠ s then m j else 0 :=
      single_le_sum (f := fun j => if x j ≠ s then m j else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = ∑ j, if x j ≠ s then m j else 0 := rfl

private theorem two_bad_weights_le {r : ℕ} (m : Fin r → ℕ) (s : Bool)
    (x : Fin r → Bool) {i k : Fin r} (hik : i ≠ k) (hi : x i ≠ s) (hk : x k ≠ s) :
    m i + m k ≤ ∑ j, if x j ≠ s then m j else 0 := by
  let f := fun j : Fin r => if x j ≠ s then m j else 0
  calc
    m i + m k = ∑ j ∈ {i, k}, f j := by simp [f, hi, hk, hik]
    _ ≤ ∑ j ∈ univ, f j := sum_le_sum_of_subset (by simp)
    _ = ∑ j, if x j ≠ s then m j else 0 := by simp [f]

/-- One charged slot is necessary when endpoint colors are different. -/
theorem le_travel_of_endpoints_ne {r A : ℕ} (a : Fin (r + 1) → ℕ)
    (s t : Bool) (x : Fin r → Bool) (hst : s ≠ t) (ha : ∀ j, A ≤ a j) :
    A ≤ travel a s t x := by
  obtain ⟨j, hj⟩ := exists_change x hst
  calc
    A ≤ a j := ha j
    _ = (if (Fin.cons s x : Fin (r + 1) → Bool) j ≠
        (Fin.snoc x t : Fin (r + 1) → Bool) j then a j else 0) := by simp [hj]
    _ ≤ ∑ k ∈ univ, if (Fin.cons s x : Fin (r + 1) → Bool) k ≠
        (Fin.snoc x t : Fin (r + 1) → Bool) k then a k else 0 :=
      single_le_sum
        (f := fun k => if (Fin.cons s x : Fin (r + 1) → Bool) k ≠
          (Fin.snoc x t : Fin (r + 1) → Bool) k then a k else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    _ = travel a s t x := rfl

/-- Two different charged slots are necessary after an internal color change. -/
theorem le_travel_of_internal_ne {r P : ℕ} (a : Fin (r + 1) → ℕ)
    (s : Bool) (x : Fin r → Bool) (hx : ∃ i, x i ≠ s)
    (ha : ∀ j k, j ≠ k → P ≤ a j + a k) :
    P ≤ travel a s s x := by
  let B := bad s x
  have hB : B.Nonempty := bad_nonempty hx
  let j := (bad s x).min' hB |>.castSucc
  let k := (bad s x).max' hB |>.succ
  have hjk : j ≠ k := two_changes_ne s x hB
  have hj := min_left_change s x hB
  have hk := max_right_change s x hB
  exact (ha j k hjk).trans (two_terms_le_travel a s s x hjk hj hk)

/-- The child and boundary charge sum has a minimum value of two times the target. -/
theorem two_mul_le_travel_add {r T : ℕ} (a : Fin (r + 1) → ℕ)
    (m : Fin r → ℕ) (s : Bool) (x : Fin r → Bool)
    (hleft : ∀ i, T ≤ a i.castSucc + m i)
    (hright : ∀ i, T ≤ a i.succ + m i)
    (hboth : ∀ i, 2 * T ≤ a i.castSucc + a i.succ + m i)
    (hx : ∃ i, x i ≠ s) :
    2 * T ≤ travel a s s x + ∑ i, if x i ≠ s then m i else 0 := by
  let B := bad s x
  have hB : B.Nonempty := bad_nonempty hx
  let i := (bad s x).min' hB
  let k := (bad s x).max' hB
  have hi : x i ≠ s := (mem_filter.mp (min'_mem (bad s x) hB)).2
  have hk : x k ≠ s := (mem_filter.mp (max'_mem (bad s x) hB)).2
  have hslots : i.castSucc ≠ k.succ := two_changes_ne s x hB
  have htravel : a i.castSucc + a k.succ ≤ travel a s s x :=
    two_terms_le_travel a s s x hslots (min_left_change s x hB) (max_right_change s x hB)
  by_cases hik : i = k
  · have htravel' : a i.castSucc + a i.succ ≤ travel a s s x := by
      simpa [hik] using htravel
    have hm := one_bad_weight_le m s x hi
    have hb := hboth i
    omega
  · have hm := two_bad_weights_le m s x hik hi hk
    have hl := hleft i
    have hr := hright k
    omega

#print axioms le_travel_of_endpoints_ne
#print axioms le_travel_of_internal_ne
#print axioms two_mul_le_travel_add

end DirectedGap
