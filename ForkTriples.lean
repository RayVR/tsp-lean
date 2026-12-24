import ForkTests

/-!
# A triple with exactly two differences

Use a list of three times q rows, with q agreements. For a repeated
split, at most half of its rows can agree. Double the weights to avoid
any condition on the parity of the counts.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

private theorem positive_group {I : Type} [Fintype I]
    (w : I → ℕ) (v : I → ℝ) (h : ∀ i, 0 < w i → 0 < v i) :
    0 ≤ ∑ i, w i * v i ∧ ((∑ i, w i) > 0 → 0 < ∑ i, w i * v i) := by
  have hn (i) (_ : i ∈ univ) : 0 ≤ w i * v i := by
    rcases Nat.eq_zero_or_pos (w i) with hw|hw
    · simp [hw]
    exact mul_nonneg (Nat.cast_nonneg _) (h i hw).le
  refine ⟨sum_nonneg hn,fun ht => ?_⟩
  obtain ⟨i,hi,hw⟩ := exists_ne_zero_of_sum_ne_zero ht.ne'
  exact sum_pos' hn ⟨i,hi,mul_pos (by positivity) (h i (Nat.pos_of_ne_zero hw))⟩

private theorem distinct_splits {q : ℕ} (hq : 0 < q)
    (n : Fin 4 → Bool → ℕ) (c : Fin 4 → Bool → ℝ)
    (ha : (∑ k, n k false) = q) (hd : (∑ k, n k true) = 2*q)
    (hn : ∀ k, k ≠ 0 → n k false + n k true = q)
    (hc : (∑ k, ∑ b, n k b * c k b) ≤ 0) :
    ∃ b : Fin 3 → Bool, (∀ j, 0 < n j.succ (b j)) ∧ (∑ j, (b j).toNat) = 2 ∧
      (∑ j, c j.succ (b j)) ≤ 0 := by
  rw [Fin.sum_univ_four] at ha hd
  have h1 := hn 1 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  have h0 : n 0 false = 0 := by omega
  have h0' : n 0 true = 0 := by omega
  let b (i j : Fin 3) := decide (i ≠ j)
  by_contra! hh
  have hp := (positive_group (fun i : Fin 3 => n i.succ false)
    (fun i => ∑ j, c j.succ (b i j)) (by
      intro i hi
      apply hh (b i)
      · intro j
        fin_cases i <;> fin_cases j <;> simp [b] at hi ⊢ <;> omega
      · fin_cases i <;> simp [b,Fin.sum_univ_three])).2 (by
        simpa [Fin.sum_univ_three,h0] using (show 0 < n 1 false + n 2 false + n 3 false by omega))
  have hc1 : n 1 true = n 2 false + n 3 false := by omega
  have hc2 : n 2 true = n 1 false + n 3 false := by omega
  have hc3 : n 3 true = n 1 false + n 2 false := by omega
  simp [Fin.sum_univ_four,Fintype.sum_bool,h0,h0',hc1,hc2,hc3] at hc
  simp [b,Fin.sum_univ_three] at hp
  linarith only [hp,hc]

private theorem repeated_split {q : ℕ} (hq : 0 < q) {s : Fin 4}
    (n : Fin 4 → Bool → ℕ) (c : Fin 4 → Bool → ℝ)
    (ha : (∑ k, n k false) = q) (hd : (∑ k, n k true) = 2*q)
    (hn : n 0 false + n 0 true = q) (hex : n s false + n s true = 0)
    (hp : ∀ k, k ≠ 0 → n k false ≤ n k true)
    (hc : (∑ k, ∑ b, n k b * c k b) ≤ 0) :
    ∃ k b, k ≠ 0 ∧ k ≠ s ∧ 0 < n 0 b ∧ 0 < n k (!b) ∧ 0 < n k true ∧
      c 0 b + c k (!b) + c k true ≤ 0 := by
  let w (i : Fin 3) := 2 * n i.succ false
  let v (i : Fin 3) := n i.succ true - n i.succ false
  have hsum (b) : (∑ i : Fin 3, n i.succ b) + n 0 b = ∑ i, n i b := by
    rw [Fin.sum_univ_succ (n := 3) (fun i => n i b),add_comm]
  have hwt : ∑ i, w i = 2 * n 0 true := by
    unfold w
    rw [← mul_sum]
    have := hsum false
    omega
  have hvt : ∑ i, v i = 2 * n 0 false := by
    unfold v
    rw [sum_tsub_distrib univ (fun i _ => hp i.succ (Fin.succ_ne_zero i))]
    have := hsum true
    have := hsum false
    omega
  by_contra! hh
  have hw := positive_group w (fun i => c 0 true + c i.succ false + c i.succ true) (by
    intro i hi
    have hle := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hit := hp i.succ (Fin.succ_ne_zero i)
    have hne : i.succ ≠ s := by intro he; rw [← he] at hex; unfold w at hi; omega
    apply hh i.succ true (Fin.succ_ne_zero i) hne <;> (try simp only [Bool.not_true]) <;>
      unfold w at hi hle hwt <;> omega)
  have hv := positive_group v (fun i => c 0 false + c i.succ true + c i.succ true) (by
    intro i hi
    have hle := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hne : i.succ ≠ s := by intro he; rw [← he] at hex; unfold v at hi; omega
    apply hh i.succ false (Fin.succ_ne_zero i) hne <;> (try simp only [Bool.not_false]) <;>
      unfold v at hi hle hvt <;> omega)
  have htotal : 0 < (∑ i, w i * (c 0 true + c i.succ false + c i.succ true)) +
      (∑ i, v i * (c 0 false + c i.succ true + c i.succ true)) := by
    by_cases he : n 0 true = 0
    · exact add_pos_of_nonneg_of_pos hw.1 (hv.2 (by omega))
    exact add_pos_of_pos_of_nonneg (hw.2 (by omega)) hv.1
  have row (i : Fin 3) :
      w i * (c i.succ false + c i.succ true) + v i * (c i.succ true + c i.succ true) =
      2 * ∑ b, n i.succ b * c i.succ b := by
    simp only [w,v,Nat.cast_sub (hp i.succ (Fin.succ_ne_zero i)),Nat.cast_mul,
      Nat.cast_ofNat,Fintype.sum_bool]
    ring
  simp only [add_assoc,mul_add (↑(w _) : ℝ) (c 0 true),
    mul_add (↑(v _) : ℝ) (c 0 false),sum_add_distrib] at htotal
  have hw' : ∑ i, (w i : ℝ) = 2 * (n 0 true : ℝ) := by exact_mod_cast hwt
  have hv' : ∑ i, (v i : ℝ) = 2 * (n 0 false : ℝ) := by exact_mod_cast hvt
  have hrest := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_add_distrib,← mul_sum] at hrest
  rw [← sum_mul,← sum_mul,hw',hv'] at htotal
  rw [Fin.sum_univ_succ,Fintype.sum_bool] at hc
  linarith only [htotal,hrest,hc]

/-- Select two differences and one agreement without a positive cost.
In a nonzero test, each split must have at least as many differences as
agreements. The zero test needs no such restriction. -/
theorem select_two {q : ℕ} (hq : 0 < q) (s : Fin 4)
    (k : Fin (3*q) → Fin 4) (D : Fin (3*q) → Bool) (cost : Fin (3*q) → ℝ)
    (hn : let n : Fin 4 → ℕ := fun a => ∑ i, if k i = a then 1 else 0
          (s = 0 → n 1 = q ∧ n 2 = q ∧ n 3 = q) ∧
          (s ≠ 0 → n 0 = q ∧ n s = 0))
    (hd : (∑ i, (D i).toNat) = 2*q)
    (hh : s ≠ 0 → ∀ a, a ≠ 0 →
      (∑ i, if k i = a ∧ D i = false then 1 else 0 : ℕ) ≤
      ∑ i, if k i = a ∧ D i = true then 1 else 0)
    (hc : (∑ i, cost i) ≤ 0) :
    ∃ j, ∃ t : Fin 3 → Fin (3*q), allowedSplit s j ∧ (∀ i, k (t i) = testState s j i) ∧
      (∑ i, (D (t i)).toNat) = 2 ∧ (∑ i, cost (t i)) ≤ 0 := by
  let S a b := univ.filter fun i => k i = a ∧ D i = b
  let n a b := (S a b).card
  have hcount a b : n a b = ∑ i, if k i = a ∧ D i = b then 1 else 0 := card_filter _ _
  have ht a : n a false + n a true = ∑ i, if k i = a then 1 else 0 := by
    rw [hcount,hcount,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases D i <;> simp
  have hd' : (∑ a, n a true) = 2*q := by
    simp only [hcount]
    rw [sum_comm,← hd]
    exact sum_congr rfl fun i _ => by cases D i <;> simp
  have ha : (∑ a, n a false) = q := by
    have ht' : (∑ a, n a false) + (∑ a, n a true) = 3*q := by
      simp only [← sum_add_distrib,ht]
      rw [sum_comm]
      simp
    omega
  have hmin a b : ∃ i, (0 < n a b → k i = a ∧ D i = b) ∧
      n a b * cost i ≤ ∑ j ∈ S a b, cost j := by
    rcases (S a b).eq_empty_or_nonempty with he|he
    · exact ⟨⟨0,by omega⟩,by simp [n,he]⟩
    obtain ⟨i,hi,hmi⟩ := exists_min_image _ cost he
    exact ⟨i,fun _ => (mem_filter.mp hi).2,by simpa [n] using sum_le_sum hmi⟩
  choose p hp hm using hmin
  let c a b := cost (p a b)
  have hcost : (∑ a, ∑ b, n a b * c a b) ≤ 0 := by
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hm a b).trans ?_
    simp only [S,sum_filter,Fintype.sum_bool,← sum_add_distrib]
    rw [sum_comm]
    convert hc using 1
    exact sum_congr rfl fun i _ => by cases D i <;> simp
  by_cases hs : s = 0
  · obtain ⟨h1,h2,h3⟩ := hn.1 hs
    have hsplit (a) (hz : a ≠ 0) : n a false + n a true = q := by
      rw [ht]
      fin_cases a
      · exact (hz rfl).elim
      · exact h1
      · exact h2
      · exact h3
    obtain ⟨b,hb,hD,hc'⟩ := distinct_splits hq n c ha hd' hsplit hcost
    refine ⟨0,fun i => p i.succ (b i),Or.inl hs,?_,?_,hc'⟩
    · intro i
      rw [(hp _ _ (hb i)).1]
      fin_cases i <;> simp [testState,hs]
    exact (sum_congr rfl fun i _ => congrArg Bool.toNat (hp _ _ (hb i)).2).trans hD
  obtain ⟨h0,hs'⟩ := hn.2 hs
  obtain ⟨a,b,ha0,has,hb,hn',ht',hc'⟩ := repeated_split hq n c ha hd'
    ((ht 0).trans h0) ((ht s).trans hs') (fun j hj => by rw [hcount,hcount]; exact hh hs j hj) hcost
  obtain ⟨k0,d0⟩ := hp _ _ hb
  obtain ⟨k1,d1⟩ := hp _ _ hn'
  obtain ⟨k2,d2⟩ := hp _ _ ht'
  refine ⟨a,![p 0 b,p a (!b),p a true],Or.inr ⟨ha0,has⟩,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [testState,hs,k0,k1,k2]
  · rw [Fin.sum_univ_three]
    change (D (p 0 b)).toNat + (D (p a (!b))).toNat + (D (p a true)).toNat = 2
    rw [d0,d1,d2]
    cases b <;> decide
  rw [Fin.sum_univ_three]
  exact hc'

#print axioms select_two
end
end RailBridge.Paired
