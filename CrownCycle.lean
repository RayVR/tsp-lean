import Crown
import CyclicPositions
import OrderedTour
import SelectedCutTours

/-!
# Cut crossings on a cycle
-/

namespace Crown

open SelectedCutTours TSPRealTours

noncomputable section

variable {k : ℕ}

/-- The position of a cell on the long cycle. -/
def cycleKey (u : Cell k) : ℕ :=
  if u.2 then 2 * k + u.1.val else u.1.val

theorem cycleKey_lt (u : Cell k) : cycleKey u < 4 * k := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [cycleKey] <;> omega

theorem cycleKey_injective : Function.Injective (cycleKey : Cell k → ℕ) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp [cycleKey] at h ⊢ <;> omega

theorem beforeCount_cycleKey (a : Cell k) :
    OrderedCycle.beforeCount cycleKey a = cycleKey a := by
  unfold OrderedCycle.beforeCount
  let f : (Finset.univ.filter fun b : Cell k => cycleKey b < cycleKey a) →
      Fin (cycleKey a) := fun b =>
    ⟨cycleKey b.val, (Finset.mem_filter.mp b.property).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c hbc
      apply Subtype.ext
      exact cycleKey_injective (congrArg Fin.val hbc)
    · intro q
      let w : Cell k :=
        if hq : q.val < 2 * k then (⟨q.val, by omega⟩, false)
        else (⟨q.val - 2 * k, by
          have hqa : q.val < cycleKey a := q.isLt
          have hak : cycleKey a < 4 * k := cycleKey_lt a
          omega⟩, true)
      have hwkey : cycleKey w = q.val := by
        by_cases hq : q.val < 2 * k
        · simp [w, cycleKey, hq]
        · simp [w, cycleKey, hq]
          omega
      have hwmem : w ∈ Finset.univ.filter fun b : Cell k => cycleKey b < cycleKey a := by
        simp [hwkey, q.isLt]
      refine ⟨⟨w, hwmem⟩, ?_⟩
      apply Fin.ext
      exact hwkey
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_coe] at hc
  simpa using hc

/-- The next cell in the long cycle. -/
def cycleNext (u : Cell k) : Cell k :=
  if h : u.1.val + 1 < 2 * k then
    (⟨u.1.val + 1, h⟩, u.2)
  else (⟨0, by have := u.1.isLt; omega⟩, !u.2)

theorem next_iff_cycleNext (hk : 2 ≤ k) (u v : Cell k) :
    OrderedCycle.next cycleKey u v ↔ v = cycleNext u := by
  have hcard : 2 ≤ Fintype.card (Cell k) := by simp [Cell]; omega
  have hpos := OrderedCycle.next_position cycleKey cycleKey_injective hcard u v
  rw [beforeCount_cycleKey u, beforeCount_cycleKey v] at hpos
  have hs : OrderedCycle.next cycleKey u (cycleNext u) := by
    apply (OrderedCycle.next_position cycleKey cycleKey_injective hcard u (cycleNext u)).mpr
    rw [beforeCount_cycleKey u, beforeCount_cycleKey (cycleNext u)]
    have hcard_eq : Fintype.card (Cell k) = 4 * k := by
      simp [Cell]
      omega
    rw [hcard_eq]
    rcases u with ⟨i, b⟩
    cases b
    · by_cases hi : i.val + 1 < 2 * k
      · have hmod : (i.val + 1) % (4 * k) = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        simp [cycleNext, cycleKey, hi, hmod]
      · have hmod : (i.val + 1) % (4 * k) = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        simp [cycleNext, cycleKey, hi, hmod]
        omega
    · by_cases hi : i.val + 1 < 2 * k
      · have hmod : (2 * k + i.val + 1) % (4 * k) = 2 * k + i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        simp [cycleNext, cycleKey, hi, hmod]
        omega
      · have heq : 2 * k + i.val + 1 = 4 * k := by omega
        simp [cycleNext, cycleKey, hi, heq]
  constructor
  · intro hn
    exact OrderedCycle.next_unique cycleKey cycleKey_injective hn hs
  · rintro rfl
    exact hs

theorem cycleNext_ne_reverse (hk : 2 ≤ k) (u : Cell k) :
    cycleNext (cycleNext u) ≠ u := by
  rcases u with ⟨i, b⟩
  cases b
  · by_cases hi : i.val + 1 < 2 * k
    · by_cases hi2 : i.val + 2 < 2 * k
      · simp [cycleNext, hi, hi2, Fin.ext_iff]
        omega
      · simp [cycleNext, hi, hi2, Fin.ext_iff]
    · have hzero : 0 + 1 < 2 * k := by omega
      simp [cycleNext, hi, hzero, Fin.ext_iff]
  · by_cases hi : i.val + 1 < 2 * k
    · by_cases hi2 : i.val + 2 < 2 * k
      · simp [cycleNext, hi, hi2, Fin.ext_iff]
        omega
      · simp [cycleNext, hi, hi2, Fin.ext_iff]
    · have hzero : 0 + 1 < 2 * k := by omega
      simp [cycleNext, hi, hzero, Fin.ext_iff]

/-- A cyclic successor for the long order has cycle span one. -/
theorem next_span (hk : 2 ≤ k) {u v : Cell k}
    (hn : OrderedCycle.next cycleKey u v) :
    u.1 ≠ v.1 ∧ span u v = 1 := by
  have hcard : 2 ≤ Fintype.card (Cell k) := by simp [Cell]; omega
  have hpos := OrderedCycle.next_position cycleKey cycleKey_injective hcard u v
  have hcard_eq : Fintype.card (Cell k) = 4 * k := by
    simp [Cell]
    omega
  rw [beforeCount_cycleKey u, beforeCount_cycleKey v] at hpos
  have hnext : cycleKey v = (cycleKey u + 1) % (4 * k) := by
    rw [hcard_eq] at hpos
    exact hpos.mp hn
  rcases u with ⟨i, b⟩
  rcases v with ⟨j, c⟩
  cases b <;> cases c <;> simp [cycleKey] at hnext ⊢
  all_goals
    have hi : i.val < 2 * k := i.isLt
    have hj : j.val < 2 * k := j.isLt
  · have hmod : (i.val + 1) % (4 * k) = i.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hnext
    constructor
    · intro hij
      exact (by omega : i.val ≠ j.val) (congrArg Fin.val hij)
    · simp only [span, Bool.false_eq, ↓reduceIte]
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
  · have hmod : (i.val + 1) % (4 * k) = i.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hnext
    have hiEq : i.val + 1 = 2 * k := by omega
    have hjEq : j.val = 0 := by omega
    constructor
    · intro hij
      have := congrArg Fin.val hij
      omega
    · simp only [span, Bool.false_eq_true, ↓reduceIte]
      rw [hjEq, Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.zero_le _), Nat.sub_zero]
      omega
  · by_cases hiLast : i.val + 1 < 2 * k
    · have hmod : (2 * k + i.val + 1) % (4 * k) = 2 * k + i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hnext
      omega

    · have hiEq : i.val + 1 = 2 * k := by omega
      have hmod : (2 * k + i.val + 1) % (4 * k) = 0 := by
        have heq : 2 * k + i.val + 1 = 4 * k := by omega
        rw [heq, Nat.mod_self]
      rw [hmod] at hnext
      have hjEq : j.val = 0 := by omega
      constructor
      · intro hij
        have := congrArg Fin.val hij
        omega
      · simp only [span, Bool.true_eq_false, ↓reduceIte]
        rw [hjEq, Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.zero_le _), Nat.sub_zero]
        omega
  · by_cases hiLast : i.val + 1 < 2 * k
    · have hmod : (2 * k + i.val + 1) % (4 * k) = 2 * k + i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hnext
      constructor
      · intro hij
        exact (by omega : i.val ≠ j.val) (congrArg Fin.val hij)
      · simp only [span, ↓reduceIte]
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
    · have hiEq : i.val + 1 = 2 * k := by omega
      have hmod : (2 * k + i.val + 1) % (4 * k) = 0 := by
        have heq : 2 * k + i.val + 1 = 4 * k := by omega
        rw [heq, Nat.mod_self]
      rw [hmod] at hnext
      omega

theorem span_one_iff (hk : 2 ≤ k) {u v : Cell k} (huv : u.1 ≠ v.1) :
    span u v = 1 ↔ cycleNext u = v ∨ cycleNext v = u := by
  constructor
  · intro hs
    rcases u with ⟨i, b⟩
    rcases v with ⟨j, c⟩
    have hij : i.val ≠ j.val := fun h => huv (Fin.ext h)
    cases b <;> cases c
    all_goals simp [span] at hs
    all_goals by_cases hijle : i.val ≤ j.val
    all_goals
      first
      | rw [Nat.dist_eq_sub_of_le hijle] at hs
      | rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_not_ge hijle)] at hs
    all_goals
      by_cases hi : i.val + 1 < 2 * k <;>
        by_cases hj : j.val + 1 < 2 * k
    all_goals simp [cycleNext, hi, hj, Fin.ext_iff]
    all_goals simp only [Prod.fst, Prod.snd] at *
    all_goals omega
  · rintro (h | h)
    · subst v
      exact (next_span hk ((next_iff_cycleNext hk u (cycleNext u)).mpr rfl)).2
    · subst u
      simpa [span, Nat.dist_comm, eq_comm] using
        (next_span hk ((next_iff_cycleNext hk v (cycleNext v)).mpr rfl)).2

private theorem up_ge_one {V : Type*} (s : V → Bool) (a z : V) (l : List V)
    (ha : s a = false) (h : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
      cases hb : s b
      · obtain ⟨v, hv, hvt⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [hb] at hvt
        · simpa [up, ha, hb] using ih b hb ⟨v, hv, hvt⟩
      · simp [up, ha, hb]

/-- A nonconstant coloring gives two or more changes on a tour. -/
theorem crossing_ge_two {V : Type*} (s : V → Bool) {r : V} {l : List V}
    (ht : IsTour r l) (hn : ∃ u v, s u ≠ s v) :
    2 ≤ crossing s r l r := by
  obtain ⟨u, v, huv⟩ := hn
  have hf : ∃ w, s w = false := by
    by_cases hu : s u = false
    · exact ⟨u, hu⟩
    · have hv : s v = false := by
        cases hs : s u <;> cases ht : s v <;> simp_all
      exact ⟨v, hv⟩
  have ht' : ∃ w, s w = true := by
    by_cases hu : s u = true
    · exact ⟨u, hu⟩
    · have hv : s v = true := by
        cases hs : s u <;> cases ht : s v <;> simp_all
      exact ⟨v, hv⟩
  cases hr : s r
  · obtain ⟨v, hv⟩ := ht'
    have hvr : v ≠ r := by
      intro h
      subst v
      simp [hr] at hv
    have hu := up_ge_one s r r l hr ⟨v, (ht.2.2 v).resolve_left hvr, hv⟩
    have hc := closed_crossing s r l
    omega
  · rw [← crossing_compl s r r l]
    obtain ⟨u, hu⟩ := hf
    have hur : u ≠ r := by
      intro h
      subst u
      simp [hr] at hu
    have hrc : sᶜ r = false := by simp [Bool.compl_eq_bnot, hr]
    have huc : sᶜ u = true := by simp [Bool.compl_eq_bnot, hu]
    have hu1 := up_ge_one sᶜ r r l hrc
      ⟨u, (ht.2.2 u).resolve_left hur, huc⟩
    have hc := closed_crossing sᶜ r l
    omega

#print axioms crossing_ge_two

end

end Crown
