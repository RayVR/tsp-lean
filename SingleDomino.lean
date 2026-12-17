import SupportClosure

/-!
# The single domino inequality
-/

namespace Domino

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- The part of one fiber with the specified height parity. -/
def parityFiber (f : V → K) (H : V → ℕ) (j : K) (t : ℕ) : Finset V :=
  univ.filter fun v => f v = j ∧ H v % 2 = t

/-- The fibers that contain a vertex with the specified height parity. -/
def active (f : V → K) (H : V → ℕ) (t : ℕ) : Finset K :=
  univ.filter fun j => (parityFiber f H j t).Nonempty

omit [DecidableEq V] in
lemma active_cover (f : V → K) (H : V → ℕ) (hf : Function.Surjective f) :
    Fintype.card K ≤ (active f H 0).card + (active f H 1).card := by
  have hsub : (univ : Finset K) ⊆ active f H 0 ∪ active f H 1 := by
    intro j hj
    obtain ⟨v, hv⟩ := hf j
    have hp := Nat.mod_lt (H v) (by norm_num : 0 < 2)
    have hz : H v % 2 = 0 ∨ H v % 2 = 1 := by omega
    rcases hz with hz | hz
    · apply mem_union_left
      simp only [active, mem_filter, mem_univ, true_and]
      exact ⟨v, by simp [parityFiber, hv, hz]⟩
    · apply mem_union_right
      simp only [active, mem_filter, mem_univ, true_and]
      exact ⟨v, by simp [parityFiber, hv, hz]⟩
  calc
    Fintype.card K = (univ : Finset K).card := by simp
    _ ≤ (active f H 0 ∪ active f H 1).card := card_le_card hsub
    _ ≤ (active f H 0).card + (active f H 1).card :=
      card_union_le (active f H 0) (active f H 1)

/-- The sum gives the cut price of each pair of vertices. -/
theorem sum_delta_active (f : V → K) (H : V → ℕ) (t : ℕ) (u v : V) :
    (∑ j ∈ active f H t, delta (parityFiber f H j t) u v) =
      if H u % 2 = t then
        if H v % 2 = t then (if f u = f v then 0 else 2) else 1
      else if H v % 2 = t then 1 else 0 := by
  classical
  have hmem (w : V) (hw : H w % 2 = t) : f w ∈ active f H t := by
    simp only [active, mem_filter, mem_univ, true_and]
    exact ⟨w, by simp [parityFiber, hw]⟩
  by_cases hu : H u % 2 = t
  · have hAu := hmem u hu
    by_cases hv : H v % 2 = t
    · have hAv := hmem v hv
      by_cases huv : f u = f v
      · simp [parityFiber, delta, hu, hv, huv]
      · have hterm (j : K) :
            (if decide (f u = j ∧ True) ≠ decide (f v = j ∧ True) then (1 : ℝ) else 0) =
              (if j = f u then 1 else 0) + (if j = f v then 1 else 0) := by
            by_cases hju : j = f u <;> by_cases hjv : j = f v <;>
              simp_all [eq_comm]
        simp only [parityFiber, delta, mem_filter, mem_univ, true_and, hu, hv,
          if_pos, huv, if_neg]
        rw [sum_congr rfl (fun j _ => hterm j)]
        rw [sum_add_distrib]
        simp [hAu, hAv, huv]
        norm_num
    · simp [parityFiber, delta, hu, hv, hAu]
  · by_cases hv : H v % 2 = t
    · have hAv := hmem v hv
      simp [parityFiber, delta, hu, hv, hAv]
    · simp [parityFiber, delta, hu, hv]

private def label (f : V → K) (H : V → ℕ) (v : V) : K × ℕ :=
  (f v, H v % 2)

private def onePrice (f : V → K) (H : V → ℕ) (u v : V) : ℝ :=
  ((step f u v + (step f u v + H u + H v) % 2 : ℕ) : ℝ)

omit [Fintype V] [DecidableEq V] [Fintype K] in
private theorem label_price (f : V → K) (H : V → ℕ) (u v : V) :
    (if label f H u = label f H v then (0 : ℝ) else 1) ≤ onePrice f H u v := by
  by_cases hf : f u = f v
  · by_cases hh : H u % 2 = H v % 2
    · simp [label, onePrice, step, hf, hh]
    · have hu : H u % 2 ≤ 1 := by
        have := Nat.mod_lt (H u) (by norm_num : 0 < 2)
        omega
      have hv : H v % 2 ≤ 1 := by
        have := Nat.mod_lt (H v) (by norm_num : 0 < 2)
        omega
      have hodd : (H u + H v) % 2 = 1 := by
        rw [Nat.add_mod]
        omega
      simp [label, onePrice, step, hf, hh, hodd]
  · simp [label, onePrice, step, hf]

omit [Fintype V] [DecidableEq V] [Fintype K] in
private theorem onePrice_nonneg (f : V → K) (H : V → ℕ) (u v : V) :
    0 ≤ onePrice f H u v := by
  unfold onePrice
  positivity

omit [Fintype V] [DecidableEq V] [Fintype K] in
private theorem onePrice_eq_two (f : V → K) (H : V → ℕ) {u v : V}
    (hf : f u ≠ f v) (hh : H u % 2 = H v % 2) : onePrice f H u v = 2 := by
  have hu := Nat.mod_lt (H u) (by norm_num : 0 < 2)
  have hv := Nat.mod_lt (H v) (by norm_num : 0 < 2)
  have hsum : (H u + H v) % 2 = 0 := by
    rw [Nat.add_mod]
    omega
  have hodd : (1 + H u + H v) % 2 = 1 := by
    rw [show 1 + H u + H v = 1 + (H u + H v) by omega, Nat.add_mod, hsum]
  norm_num [onePrice, step, hf, hodd]

private theorem active_cut {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → K) (H : V → ℕ) (t : ℕ) (hc : 2 ≤ (active f H t).card)
    {j : K} (hj : j ∈ active f H t) : 2 ≤ cutWeight x (parityFiber f H j t) := by
  have hne : (parityFiber f H j t).Nonempty := (mem_filter.mp hj).2
  obtain ⟨k, hk, hkj⟩ := (active f H t).exists_ne_of_one_lt_card (by omega) j
  have hkne : (parityFiber f H k t).Nonempty := (mem_filter.mp hk).2
  apply hx.subtour _ hne
  intro he
  obtain ⟨v, hv⟩ := hkne
  have hv' : v ∈ parityFiber f H j t := by rw [he]; exact mem_univ v
  exact hkj ((mem_filter.mp hv).2.1.symm.trans (mem_filter.mp hv').2.1)

private theorem lower_of_active {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → K) (H : V → ℕ) (t : ℕ) (hk : 3 ≤ Fintype.card K)
    (hc : Fintype.card K + 1 ≤ 2 * (active f H t).card) :
    (Fintype.card K : ℝ) + 1 ≤ objective (onePrice f H) x := by
  have hcard : 2 ≤ (active f H t).card := by omega
  have hcuts : (2 : ℝ) * (active f H t).card ≤
      ∑ j ∈ active f H t, cutWeight x (parityFiber f H j t) := by
    calc
      (2 : ℝ) * (active f H t).card = ∑ _j ∈ active f H t, (2 : ℝ) := by
        simp
        ring
      _ ≤ ∑ j ∈ active f H t, cutWeight x (parityFiber f H j t) :=
        sum_le_sum fun j hj => active_cut hx f H t hcard hj
  have hdelta : objective
      (fun u v => ∑ j ∈ active f H t, delta (parityFiber f H j t) u v) x =
      ∑ j ∈ active f H t, cutWeight x (parityFiber f H j t) := by
    rw [objective_sum]
    exact sum_congr rfl fun j _ => objective_delta hx.symm _
  have hpoint (u v : V) :
      (∑ j ∈ active f H t, delta (parityFiber f H j t) u v) ≤ onePrice f H u v := by
    rw [sum_delta_active]
    by_cases hu : H u % 2 = t
    · by_cases hv : H v % 2 = t
      · by_cases huv : f u = f v
        · simp [hu, hv, huv, onePrice_nonneg f H u v]
        · rw [if_pos hu, if_pos hv, if_neg huv, onePrice_eq_two f H huv (hu.trans hv.symm)]
      · rw [if_pos hu, if_neg hv]
        have hlabel : label f H u ≠ label f H v := by
          intro he
          have hsnd : H u % 2 = H v % 2 := by simpa [label] using congrArg Prod.snd he
          exact hv (hsnd.symm.trans hu)
        simpa [hlabel] using label_price f H u v
    · by_cases hv : H v % 2 = t
      · rw [if_neg hu, if_pos hv]
        have hlabel : label f H u ≠ label f H v := by
          intro he
          have hsnd : H u % 2 = H v % 2 := by simpa [label] using congrArg Prod.snd he
          exact hu (hsnd.trans hv)
        simpa [hlabel] using label_price f H u v
      · rw [if_neg hu, if_neg hv]
        exact onePrice_nonneg f H u v
  have hdom := HalfCuts.objective_mono hx hpoint
  rw [hdelta] at hdom
  have hreal : (Fintype.card K : ℝ) + 1 ≤ (2 : ℝ) * (active f H t).card := by
    exact_mod_cast hc
  linarith

/-- The lower bound is the odd number of fibers plus one. -/
theorem one_lower {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (f : V → K) (H : V → ℕ)
    (hf : Function.Surjective f) (hk : 3 ≤ Fintype.card K) (ho : Odd (Fintype.card K)) :
    (Fintype.card K : ℝ) + 1 ≤
      objective (fun u v => ((step f u v + (step f u v + H u + H v) % 2 : ℕ) : ℝ)) x := by
  have hcover := active_cover f H hf
  have hodd := Nat.odd_iff.mp ho
  by_cases hzero : Fintype.card K + 1 ≤ 2 * (active f H 0).card
  · exact lower_of_active hx f H 0 hk hzero
  · have hone : Fintype.card K + 1 ≤ 2 * (active f H 1).card := by omega
    exact lower_of_active hx f H 1 hk hone

/-- A domino with three parts has a minimum objective value of four or more. -/
theorem single_lower {V J : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (i : J) (P : J → V → Fin 3)
    (H : V → ℕ) (hp : Function.Surjective (P i)) :
    4 ≤ objective (price {i} P H) x := by
  classical
  have hprice : price {i} P H =
      fun u v => ((step (P i) u v + (step (P i) u v + H u + H v) % 2 : ℕ) : ℝ) := by
    funext u v
    simp only [price, count, extra, sum_singleton]
    push_cast
    rfl
  rw [hprice]
  have h := one_lower hx (P i) H hp (by norm_num)
    (⟨1, by norm_num⟩ : Odd (Fintype.card (Fin 3)))
  norm_num [Nat.cast_add] at h
  simpa only [Nat.cast_add] using h

#print axioms active_cover
#print axioms sum_delta_active
#print axioms one_lower
#print axioms single_lower

end

end Domino
