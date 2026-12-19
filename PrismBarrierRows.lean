import PrismBase
import PrismPoint

/-!
# Row feasibility and cross-column sums for the prism barrier

This file proves subtour feasibility, the sum of cross-column edges, and the entry bound
at `a = 2 / 3` for `x n a` when `3 ≤ n`.
-/

open scoped BigOperators

namespace PrismBarrier

open FractionalCuts PrismPoint

variable {n : ℕ} [NeZero n]

private lemma addRight_one_connected (s : Fin n → Bool)
    (h : ∀ i : Fin n, s (i + 1) = s i) (i j : Fin n) : s i = s j := by
  have hnat : ∀ k : ℕ, s (k : Fin n) = s 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.cast_succ, h, ih]
  have hi : s i = s 0 := by
    simpa [Fin.cast_val_eq_self] using hnat i.val
  have hj : s j = s 0 := by
    simpa [Fin.cast_val_eq_self] using hnat j.val
  exact hi.trans hj.symm

/-- A nonconstant Boolean map on a cyclic row crosses a minimum of two edges. -/
theorem row_mismatch_ge_two (f : Fin n → Bool) (hsplit : ∃ i j : Fin n, f i ≠ f j) :
    2 ≤ ∑ i : Fin n, edgeCutNat (f i) (f (i + 1)) :=
  perm_mismatch_ge_two (Equiv.addRight (1 : Fin n)) addRight_one_connected f hsplit

/-- Each diagonal entry of `x n a` equals `0` when `3 ≤ n`. -/
theorem x_diag_zero (hn : 3 ≤ n) (a : ℝ) (v : City n) : x n a v v = 0 := by
  unfold x
  have hne : v.1 + 1 ≠ v.1 := add_one_ne_self hn v.1
  simp [hne]

/-- Each entry of `x n a` is `0` or more when `0 ≤ a` and `a ≤ 1`. -/
theorem x_nonneg {a : ℝ} (ha : 0 ≤ a) (hau : a ≤ 1) (v w : City n) : 0 ≤ x n a v w := by
  unfold x
  split_ifs <;> linarith

omit [NeZero n] in
private lemma sum_rung_edgeInd (u v : City n) :
    (∑ i : Fin n, edgeInd (i, false) (i, true) u v) =
      if u.1 = v.1 ∧ u.2 ≠ v.2 then 1 else 0 := by
  have hdir : ∀ (c₁ c₂ : Bool),
      (∑ i : Fin n, if u = (i, c₁) ∧ v = (i, c₂) then (1 : ℝ) else 0) =
        if u.1 = v.1 ∧ u.2 = c₁ ∧ v.2 = c₂ then 1 else 0 := by
    intro c₁ c₂
    rcases u with ⟨i₁, b₁⟩
    rcases v with ⟨i₂, b₂⟩
    by_cases h : i₁ = i₂ ∧ b₁ = c₁ ∧ b₂ = c₂
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((i₁, b₁) = (i, c₁) ∧ (i₂, b₂) = (i, c₂)) := by
        rintro ⟨h1, h2⟩
        simp only [Prod.mk.injEq] at h1 h2
        exact h ⟨h1.1.trans h2.1.symm, h1.2, h2.2⟩
      exact if_neg hnot
  unfold edgeInd
  rw [Finset.sum_add_distrib, hdir false true, hdir true false]
  rcases u with ⟨i₁, b₁⟩
  rcases v with ⟨i₂, b₂⟩
  cases b₁ <;> cases b₂ <;> by_cases hi : i₁ = i₂ <;> simp [hi]

private lemma sum_horiz_edgeInd (hn : 3 ≤ n) (b : Bool) (u v : City n) :
    (∑ i : Fin n, edgeInd (i, b) (i + 1, b) u v) =
      if u.2 = b ∧ v.2 = b ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) then 1 else 0 := by
  rcases u with ⟨i₁, b₁⟩
  rcases v with ⟨i₂, b₂⟩
  have h1 :
      (∑ i : Fin n, if (i₁, b₁) = (i, b) ∧ (i₂, b₂) = (i + 1, b) then (1 : ℝ) else 0) =
        if b₁ = b ∧ b₂ = b ∧ i₁ + 1 = i₂ then 1 else 0 := by
    by_cases h : b₁ = b ∧ b₂ = b ∧ i₁ + 1 = i₂
    · rcases h with ⟨rfl, rfl, hstep⟩
      rw [Finset.sum_eq_single i₁]
      · simp [hstep.symm]
      · intro i _ hi
        simp [Prod.mk.injEq, Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((i₁, b₁) = (i, b) ∧ (i₂, b₂) = (i + 1, b)) := by
        rintro ⟨ha, hb⟩
        simp only [Prod.mk.injEq] at ha hb
        exact h ⟨ha.2, hb.2, by rw [ha.1, hb.1]⟩
      exact if_neg hnot
  have h2 :
      (∑ i : Fin n, if (i₁, b₁) = (i + 1, b) ∧ (i₂, b₂) = (i, b) then (1 : ℝ) else 0) =
        if b₁ = b ∧ b₂ = b ∧ i₂ + 1 = i₁ then 1 else 0 := by
    by_cases h : b₁ = b ∧ b₂ = b ∧ i₂ + 1 = i₁
    · rcases h with ⟨rfl, rfl, hstep⟩
      rw [Finset.sum_eq_single i₂]
      · simp [hstep.symm]
      · intro i _ hi
        simp [Prod.mk.injEq, Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ ((i₁, b₁) = (i + 1, b) ∧ (i₂, b₂) = (i, b)) := by
        rintro ⟨ha, hb⟩
        simp only [Prod.mk.injEq] at ha hb
        exact h ⟨ha.2, hb.2, by rw [hb.1, ha.1]⟩
      exact if_neg hnot
  unfold edgeInd
  rw [Finset.sum_add_distrib, h1, h2]
  by_cases hb1 : b₁ = b <;> by_cases hb2 : b₂ = b
  · by_cases hs1 : i₁ + 1 = i₂
    · have hs2 : ¬ (i₂ + 1 = i₁) := by
        intro hs2
        have htwo : i₁ + 1 + 1 = i₁ := by rw [hs1, hs2]
        exact add_one_ne_sub_one hn i₁ (eq_sub_of_add_eq htwo)
      simp [hb1, hb2, hs1, hs2]
    · by_cases hs2 : i₂ + 1 = i₁ <;> simp [hb1, hb2, hs1, hs2]
  · simp [hb1, hb2]
  · simp [hb1, hb2]
  · simp [hb1, hb2]

/-- The prism point `x n a` equals a weighted sum of rung and row edge indicators. -/
theorem x_eq_sum_edgeInd (hn : 3 ≤ n) (a : ℝ) (u v : City n) :
    x n a u v =
      ∑ i : Fin n,
        (a * edgeInd (i, false) (i, true) u v +
         (1 - a / 2) * edgeInd (i, false) (i + 1, false) u v +
         (1 - a / 2) * edgeInd (i, true) (i + 1, true) u v) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_rung_edgeInd, sum_horiz_edgeInd hn false, sum_horiz_edgeInd hn true]
  rcases u with ⟨i₁, b₁⟩
  rcases v with ⟨i₂, b₂⟩
  unfold x
  cases b₁ <;> cases b₂ <;> simp

omit [NeZero n] in
private lemma cutWeight_add_fn (y z : City n → City n → ℝ) (U : Finset (City n)) :
    cutWeight (fun u v => y u v + z u v) U = cutWeight y U + cutWeight z U := by
  unfold cutWeight crossWeight
  simp_rw [Finset.sum_add_distrib]

omit [NeZero n] in
private lemma cutWeight_const_mul_fn (c : ℝ) (y : City n → City n → ℝ) (U : Finset (City n)) :
    cutWeight (fun u v => c * y u v) U = c * cutWeight y U := by
  unfold cutWeight crossWeight
  simp_rw [Finset.mul_sum]

omit [NeZero n] in
private lemma cutWeight_sum_fn {ι : Type*} (s : Finset ι)
    (f : ι → City n → City n → ℝ) (U : Finset (City n)) :
    cutWeight (fun u v => ∑ i ∈ s, f i u v) U = ∑ i ∈ s, cutWeight (f i) U := by
  unfold cutWeight crossWeight
  calc
    ∑ u ∈ U, ∑ v ∈ Uᶜ, ∑ i ∈ s, f i u v
        = ∑ u ∈ U, ∑ i ∈ s, ∑ v ∈ Uᶜ, f i u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ u ∈ U, ∑ v ∈ Uᶜ, f i u v := Finset.sum_comm

/-- Cut weight of `x n a` as a weighted sum of split rungs and split row edges. -/
theorem cutWeight_x (hn : 3 ≤ n) (a : ℝ) (U : Finset (City n)) :
    cutWeight (x n a) U =
      a * (∑ i : Fin n, edgeCut (decide ((i, false) ∈ U)) (decide ((i, true) ∈ U))) +
      (1 - a / 2) *
        (∑ i : Fin n, edgeCut (decide ((i, false) ∈ U)) (decide ((i + 1, false) ∈ U))) +
      (1 - a / 2) *
        (∑ i : Fin n, edgeCut (decide ((i, true) ∈ U)) (decide ((i + 1, true) ∈ U))) := by
  have hfun :
      x n a = fun u v =>
        ∑ i : Fin n,
          (a * edgeInd (i, false) (i, true) u v +
           (1 - a / 2) * edgeInd (i, false) (i + 1, false) u v +
           (1 - a / 2) * edgeInd (i, true) (i + 1, true) u v) := by
    funext u v
    exact x_eq_sum_edgeInd hn a u v
  rw [hfun, cutWeight_sum_fn]
  simp_rw [cutWeight_add_fn, cutWeight_const_mul_fn, cutWeight_edgeInd]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Each vertex of `x n a` has degree `2` when `3 ≤ n`. -/
theorem degree_x (hn : 3 ≤ n) (a : ℝ) (v : City n) : degree (x n a) v = 2 := by
  rcases v with ⟨k, b⟩
  unfold degree
  rw [cutWeight_x hn a {(k, b)}]
  have hrung :
      (∑ i : Fin n, edgeCut (decide ((i, false) ∈ ({(k, b)} : Finset (City n))))
        (decide ((i, true) ∈ ({(k, b)} : Finset (City n))))) = 1 := by
    rw [Finset.sum_eq_single k]
    · cases b <;> simp [edgeCut]
    · intro i _ hi
      simp [edgeCut, hi]
    · simp
  have hrow_same : ∀ c : Bool, c = b →
      (∑ i : Fin n, edgeCut (decide ((i, c) ∈ ({(k, b)} : Finset (City n))))
        (decide ((i + 1, c) ∈ ({(k, b)} : Finset (City n))))) = 2 := by
    intro c hc
    subst hc
    have hterm : ∀ i : Fin n,
        edgeCut (decide ((i, c) ∈ ({(k, c)} : Finset (City n))))
          (decide ((i + 1, c) ∈ ({(k, c)} : Finset (City n)))) =
          (if i = k then (1 : ℝ) else 0) + (if i + 1 = k then 1 else 0) := by
      intro i
      have hn1 : n ≠ 1 := by omega
      by_cases hi : i = k
      · have hi1 : i + 1 ≠ k := by
          rw [hi]
          exact add_one_ne_self hn k
        simp [edgeCut, hi, hi1, hn1]
      · by_cases hi1 : i + 1 = k <;> simp [edgeCut, hi, hi1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, if i = k then (1 : ℝ) else 0) = 1 := by simp
    have h2 : (∑ i : Fin n, if i + 1 = k then (1 : ℝ) else 0) = 1 := by
      change (∑ i : Fin n, if (Equiv.addRight (1 : Fin n)) i = k then (1 : ℝ) else 0) = 1
      rw [Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => if i = k then (1 : ℝ) else 0)]
      simp
    rw [h1, h2]
    norm_num
  have hrow_diff : ∀ c : Bool, c ≠ b →
      (∑ i : Fin n, edgeCut (decide ((i, c) ∈ ({(k, b)} : Finset (City n))))
        (decide ((i + 1, c) ∈ ({(k, b)} : Finset (City n))))) = 0 := by
    intro c hc
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [edgeCut, hc]
  rw [hrung]
  cases b
  · rw [hrow_same false rfl, hrow_diff true (by decide)]
    ring
  · rw [hrow_diff false (by decide), hrow_same true rfl]
    ring

/-- The cut weight of `x n a` is `2` or more for each nontrivial cut. -/
theorem subtour_x (hn : 3 ≤ n) {a : ℝ} (ha : 0 ≤ a) (hau : a ≤ 1)
    (hmin : 2 ≤ (n : ℝ) * a) (U : Finset (City n))
    (hU : U.Nonempty) (hUu : U ≠ Finset.univ) :
    2 ≤ cutWeight (x n a) U := by
  let f0 : Fin n → Bool := fun i => decide ((i, false) ∈ U)
  let f1 : Fin n → Bool := fun i => decide ((i, true) ∈ U)
  let rNat : ℕ := ∑ i : Fin n, edgeCutNat (f0 i) (f1 i)
  let h0Nat : ℕ := ∑ i : Fin n, edgeCutNat (f0 i) (f0 (i + 1))
  let h1Nat : ℕ := ∑ i : Fin n, edgeCutNat (f1 i) (f1 (i + 1))
  have hcut :
      cutWeight (x n a) U =
        a * (rNat : ℝ) + (1 - a / 2) * (h0Nat : ℝ) + (1 - a / 2) * (h1Nat : ℝ) := by
    rw [cutWeight_x hn a U]
    have hr : (∑ i : Fin n, edgeCut (f0 i) (f1 i)) = (rNat : ℝ) := by
      simp only [rNat, edgeCut_eq_cast, Nat.cast_sum]
    have hh0 : (∑ i : Fin n, edgeCut (f0 i) (f0 (i + 1))) = (h0Nat : ℝ) := by
      simp only [h0Nat, edgeCut_eq_cast, Nat.cast_sum]
    have hh1 : (∑ i : Fin n, edgeCut (f1 i) (f1 (i + 1))) = (h1Nat : ℝ) := by
      simp only [h1Nat, edgeCut_eq_cast, Nat.cast_sum]
    change a * (∑ i : Fin n, edgeCut (f0 i) (f1 i)) +
        (1 - a / 2) * (∑ i : Fin n, edgeCut (f0 i) (f0 (i + 1))) +
        (1 - a / 2) * (∑ i : Fin n, edgeCut (f1 i) (f1 (i + 1))) = _
    rw [hr, hh0, hh1]
  rw [hcut]
  have hcoef : 0 ≤ 1 - a / 2 := by linarith
  have hr_nonneg : (0 : ℝ) ≤ (rNat : ℝ) := Nat.cast_nonneg rNat
  have hh0_nonneg : (0 : ℝ) ≤ (h0Nat : ℝ) := Nat.cast_nonneg h0Nat
  have hh1_nonneg : (0 : ℝ) ≤ (h1Nat : ℝ) := Nat.cast_nonneg h1Nat
  by_cases hc0 : ∀ i j : Fin n, f0 i = f0 j
  · by_cases hc1 : ∀ i j : Fin n, f1 i = f1 j
    · have hdiff0 : f0 0 ≠ f1 0 := by
        intro heq
        cases hv : f0 0
        · rcases hU with ⟨⟨i, b⟩, hib⟩
          cases b
          · have hfalse : f0 i = false := (hc0 i 0).trans hv
            simp [f0, hib] at hfalse
          · have hfalse : f1 i = false := (hc1 i 0).trans (heq.symm.trans hv)
            simp [f1, hib] at hfalse
        · apply hUu
          ext ⟨i, b⟩
          simp only [Finset.mem_univ, iff_true]
          cases b
          · have htrue : f0 i = true := (hc0 i 0).trans hv
            simpa [f0] using htrue
          · have htrue : f1 i = true := (hc1 i 0).trans (heq.symm.trans hv)
            simpa [f1] using htrue
      have hr_eq : rNat = n := by
        have hterm : ∀ i : Fin n, edgeCutNat (f0 i) (f1 i) = 1 := by
          intro i
          have hne : f0 i ≠ f1 i := by
            rw [hc0 i 0, hc1 i 0]
            exact hdiff0
          simp [edgeCutNat, hne]
        simp [rNat, hterm]
      have hr_real : (rNat : ℝ) = (n : ℝ) := by exact_mod_cast hr_eq
      rw [hr_real]
      nlinarith
    · push_neg at hc1
      have hh1_ge : (2 : ℝ) ≤ (h1Nat : ℝ) := by
        exact_mod_cast row_mismatch_ge_two f1 hc1
      obtain ⟨i, j, hij⟩ := hc1
      have hr_ge_one_nat : 1 ≤ rNat := by
        have hex : ∃ k : Fin n, f0 k ≠ f1 k := by
          by_cases hki : f0 i = f1 i
          · refine ⟨j, fun hkj => hij ?_⟩
            exact hki.symm.trans ((hc0 i j).trans hkj)
          · exact ⟨i, hki⟩
        obtain ⟨k, hk⟩ := hex
        have hterm : edgeCutNat (f0 k) (f1 k) = 1 := by simp [edgeCutNat, hk]
        calc
          1 = edgeCutNat (f0 k) (f1 k) := hterm.symm
          _ ≤ rNat :=
            Finset.single_le_sum (f := fun x : Fin n => edgeCutNat (f0 x) (f1 x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hr_ge : (1 : ℝ) ≤ (rNat : ℝ) := by exact_mod_cast hr_ge_one_nat
      nlinarith
  · push_neg at hc0
    have hh0_ge : (2 : ℝ) ≤ (h0Nat : ℝ) := by
      exact_mod_cast row_mismatch_ge_two f0 hc0
    by_cases hc1 : ∀ i j : Fin n, f1 i = f1 j
    · obtain ⟨i, j, hij⟩ := hc0
      have hr_ge_one_nat : 1 ≤ rNat := by
        have hex : ∃ k : Fin n, f0 k ≠ f1 k := by
          by_cases hki : f0 i = f1 i
          · refine ⟨j, fun hkj => hij ?_⟩
            exact hki.trans ((hc1 i j).trans hkj.symm)
          · exact ⟨i, hki⟩
        obtain ⟨k, hk⟩ := hex
        have hterm : edgeCutNat (f0 k) (f1 k) = 1 := by simp [edgeCutNat, hk]
        calc
          1 = edgeCutNat (f0 k) (f1 k) := hterm.symm
          _ ≤ rNat :=
            Finset.single_le_sum (f := fun x : Fin n => edgeCutNat (f0 x) (f1 x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hr_ge : (1 : ℝ) ≤ (rNat : ℝ) := by exact_mod_cast hr_ge_one_nat
      nlinarith
    · push_neg at hc1
      have hh1_ge : (2 : ℝ) ≤ (h1Nat : ℝ) := by
        exact_mod_cast row_mismatch_ge_two f1 hc1
      nlinarith

/-- The prism point `x n a` obeys all Held-Karp subtour constraints. -/
theorem x_feasible (hn : 3 ≤ n) {a : ℝ}
    (ha : 0 ≤ a) (hau : a ≤ 1) (hmin : 2 ≤ (n : ℝ) * a) :
    FractionalCuts.SubtourFeasible (x n a) :=
  ⟨x_symm a, x_diag_zero hn a, x_nonneg ha hau, degree_x hn a, subtour_x hn ha hau hmin⟩

/-- Each row of `x n a` has sum `2` when `3 ≤ n`. -/
private lemma x_row_sum (hn : 3 ≤ n) (a : ℝ) (v : City n) :
    ∑ w : City n, x n a v w = 2 := by
  have hdeg := degree_x hn a v
  unfold degree cutWeight crossWeight at hdeg
  rw [Finset.sum_singleton] at hdeg
  rw [← Finset.add_sum_erase Finset.univ (fun w => x n a v w) (Finset.mem_univ v),
    x_diag_zero hn a v, zero_add]
  have herase : Finset.univ.erase v = ({v} : Finset (City n))ᶜ := by
    ext w
    simp [eq_comm]
  rw [herase]
  exact hdeg

/-- The sum of `x n a` on ordered cross-column pairs equals `2 * n * (2 - a)`. -/
theorem x_cross_sum (hn : 3 ≤ n) (a : ℝ) :
    (∑ e ∈ (Finset.univ.filter (fun e : City n × City n => e.1.1 ≠ e.2.1)),
      x n a e.1 e.2) = 2 * (n : ℝ) * (2 - a) := by
  rw [Finset.sum_filter]
  have hprod :
      (∑ e : City n × City n, if e.1.1 ≠ e.2.1 then x n a e.1 e.2 else 0) =
        ∑ v : City n, ∑ w : City n, if v.1 ≠ w.1 then x n a v w else 0 := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  have hinner : ∀ v : City n,
      (∑ w : City n, if v.1 ≠ w.1 then x n a v w else 0) = 2 - a := by
    intro v
    have hsplit :
        (∑ w : City n, if v.1 ≠ w.1 then x n a v w else 0) +
          (∑ w : City n, if v.1 = w.1 then x n a v w else 0) =
          ∑ w : City n, x n a v w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : v.1 = w.1 <;> simp [h]
    have hsame : (∑ w : City n, if v.1 = w.1 then x n a v w else 0) = a := by
      rw [Finset.sum_eq_single (v.1, !v.2)]
      · rcases v with ⟨i, b⟩
        cases b <;> simp [x]
      · intro w _ hne
        by_cases hcol : v.1 = w.1
        · have hrow : w.2 = v.2 := by
            rcases v with ⟨i, b⟩
            rcases w with ⟨j, c⟩
            simp only at hcol
            cases b <;> cases c <;> simp_all
          have hwv : w = v := Prod.ext hcol.symm hrow
          rw [hwv, if_pos rfl, x_diag_zero hn a v]
        · simp [hcol]
      · simp
    have htot := x_row_sum hn a v
    linarith
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- Each entry of `x n (2 / 3)` is `2 / 3` or less. -/
theorem x_two_thirds_le (v w : City n) : x n (2 / 3) v w ≤ 2 / 3 := by
  unfold x
  split_ifs <;> norm_num

#print axioms x_feasible
#print axioms x_cross_sum
#print axioms x_two_thirds_le

end PrismBarrier
