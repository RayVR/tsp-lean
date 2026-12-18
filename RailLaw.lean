import RailTour

/-!
# Probabilities for a single chain

A through traversal uses one copy of each edge. An interior split omits
one edge and doubles the other edges. The two extreme positions double
all edges. The exterior graph must supply compatible paths.
-/

namespace RailMixture

open Finset

/-- Set the through mass `t` and the two masses `a, b` for empty parts.
The mean multiplicity on edge `i` is `2 - t - 2 * μ (i + 1)`.
Equal interior masses suffice if a distribution meets the cap. -/
theorem split_law_iff {n : ℕ} (hn : 0 < n) {t a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    (∃ μ : ℕ → ℝ, (∀ q, 0 ≤ μ q) ∧ μ 0 = a ∧ μ (n+1) = b ∧
      t + ∑ q ∈ range (n+2), μ q = 1 ∧
      ∀ i < n, 2 - t - 2 * μ (i+1) ≤ 1 + s) ↔
    t + a + b ≤ 1 ∧ (n : ℝ) * (1 - s - t) ≤ 2 * (1 - t - a - b) := by
  constructor
  · rintro ⟨μ, hμ, h₀, h₁, hsum, hcap⟩
    rw [sum_range_succ, sum_range_succ', h₀, h₁] at hsum
    have hpos := sum_nonneg (s := range n) (f := fun i => μ (i+1)) (fun i _ => hμ _)
    have hs := sum_le_sum (s := range n) fun i hi =>
      (show 1 - s - t ≤ 2 * μ (i+1) by linarith only [hcap i (mem_range.mp hi)])
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs
    constructor <;> linarith
  · rintro ⟨h, hcap⟩
    let d := (1 - t - a - b) / (n : ℝ)
    have hd : 0 ≤ d := div_nonneg (by linarith) (by positivity)
    let μ := fun q : ℕ => if q = 0 then a else if q = n+1 then b else d
    have mid (i : ℕ) (hi : i < n) : μ (i+1) = d := by
      simp [μ, hi.ne]
    have hd' : (n : ℝ) * d = 1 - t - a - b :=
      mul_div_cancel₀ _ (by positivity)
    refine ⟨μ, fun q => ?_, by simp [μ], by simp [μ], ?_, ?_⟩
    · dsimp only [μ]
      split_ifs <;> assumption
    · rw [sum_range_succ, sum_range_succ',
        sum_congr rfl (fun i hi => mid i (mem_range.mp hi)), sum_const, card_range,
        nsmul_eq_mul, hd']
      simp only [μ, if_pos rfl, Nat.succ_ne_zero, if_false, if_true]
      ring
    · intro i hi
      rw [mid i hi]
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
      linarith only [hd', hcap]

/-- In the zigzag rule, edge `i` survives on splits `i, i+2`. Only splits
`i, i+1` omit the link across center `i`. The two tests apply only to the marked contributions. -/
theorem marked_splits_iff {n : ℕ} (hn : 0 < n) (μ : ℕ → ℝ) (s t : ℝ)
    (hnorm : t + ∑ q ∈ range (n+2), μ q = 1) :
    ((∀ i < n, t + μ i + μ (i+2) = 1 - s) ∧
      (∀ i ≤ n, 1 - t - μ i - μ (i+1) = s)) ↔
    (∀ q < n+2, μ q = s / n) ∧ t = 1 - ((n : ℝ)+2) * (s / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨he, hs⟩
    have step (q : ℕ) (hq : q ≤ n) : μ (q+1) = μ q := by
      by_cases h : q < n
      · linarith only [he q h, hs (q+1) h]
      obtain ⟨i, rfl⟩ : ∃ i, q = i+1 := ⟨q-1, by omega⟩
      linarith only [he i (by omega), hs i (by omega)]
    have flat (q : ℕ) (hq : q < n+2) : μ q = μ 0 := by
      induction q with
      | zero => rfl
      | succ i ih => exact (step i (by omega)).trans (ih (by omega))
    rw [sum_congr rfl (fun q hq => flat q (mem_range.mp hq)), sum_const, card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at hnorm
    have h₀ : μ 0 = s / n := (eq_div_iff hn').mpr (by
      linarith only [hnorm, hs 0 (Nat.zero_le _), step 0 (Nat.zero_le _)])
    rw [h₀] at hnorm
    exact ⟨fun q hq => (flat q hq).trans h₀, by linarith⟩
  · rintro ⟨h, rfl⟩
    constructor
    · intro i hi
      rw [h i (by omega), h (i+2) (by omega)]
      field_simp
      ring
    · intro i hi
      rw [h i (by omega), h (i+1) (by omega)]
      field_simp
      ring

open TSPRealTours

variable {V : Type}

private theorem interior_sum (c : V → V → ℝ) (I : List V) :
    (∑ i ∈ range (I.length-1), (line c (I.take (i+1)) + line c (I.drop (i+1)))) =
    (((I.length-1 : ℕ) : ℝ) - 1) * line c I := by
  induction I with
  | nil => simp [line]
  | cons a T ih =>
    cases T with
    | nil => simp [line]
    | cons b L =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [sum_range_succ']
      have term (i : ℕ) :
          line c ((a :: b :: L).take (i+1+1)) + line c ((a :: b :: L).drop (i+1+1)) =
            c a b + (line c ((b :: L).take (i+1)) + line c ((b :: L).drop (i+1))) := by
        simp [line, add_assoc]
      simp_rw [term]
      rw [sum_add_distrib, sum_const, card_range, ih]
      simp only [nsmul_eq_mul, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, line, Nat.cast_add, Nat.cast_one]
      ring

/-- Use the same exterior at each interior split. Each split omits one edge.
The inequality adds the costs of all interior positions. -/
theorem interior_paths [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hc : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d)
    (r : V) (m : ℝ) (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (I J K : List V) (hJ : J ≠ []) (hK : K ≠ [])
    (hn : (I ++ J ++ K).Nodup) (hall : ∀ v : V, v ∈ I ++ J ++ K) :
    ((I.length - 1 : ℕ) : ℝ) * m ≤ ((I.length - 1 : ℕ) : ℝ) *
      (line c J + line c K + c (J.headD r) (I.headD r) + c (I.headD r) (K.headD r) +
        c (J.getLast?.getD r) (I.getLast?.getD r) +
        c (I.getLast?.getD r) (K.getLast?.getD r)) +
      2 * (((I.length - 1 : ℕ) : ℝ) - 1) * line c I := by
  let E := line c J + line c K + c (J.headD r) (I.headD r) + c (I.headD r) (K.headD r) +
    c (J.getLast?.getD r) (I.getLast?.getD r) +
    c (I.getLast?.getD r) (K.getLast?.getD r)
  have term (i : ℕ) (hi : i ∈ range (I.length - 1)) :
      m ≤ E + 2 * (line c (I.take (i+1)) + line c (I.drop (i+1))) := by
    have hi' := mem_range.mp hi
    have h₀ : I.take (i+1) ≠ [] := by
      intro h
      have he := congrArg List.length h
      rw [List.length_take, List.length_nil] at he
      omega
    have h₁ : (I.drop (i+1)).reverse ≠ [] := by
      intro h
      have he := congrArg List.length h
      rw [List.length_reverse, List.length_drop, List.length_nil] at he
      omega
    have h := rail_tour c hc r m hmin I J K hJ hK hn hall (i+1) (by omega)
    have a := link_triangle c hc ht r (J.headD r) (K.headD r) _ h₀
    have b := link_triangle c hc ht r (J.getLast?.getD r) (K.getLast?.getD r) _ h₁
    have he (L : List V) (q : ℕ) : (L.take (q+1)).headD r = L.headD r := by
      cases L <;> simp
    have he' : (I.drop (i+1)).reverse.headD r = I.getLast?.getD r := by
      rw [List.reverse_drop, show I.length - (i+1) = I.length - (i+2) + 1 by omega, he]
      cases hr : I.reverse with
      | nil => simp [List.reverse_eq_nil_iff.mp hr]
      | cons a L => rw [← List.reverse_reverse I, hr]; simp
    rw [he] at a
    rw [he', line_reverse c hc] at b
    unfold E
    linarith only [h, a, b]
  have hs := sum_le_sum term
  rw [sum_const, sum_add_distrib, sum_const, ← mul_sum, interior_sum, card_range,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc] at hs
  exact hs

/-- The exterior cost includes the contacts with the chain.
The target `z` can be the cost of a subtour point with this unit chain.
The test uses lower bounds on one-path and two-path exterior costs.
A state with zero mass needs no realization. -/
theorem unit_chain_bound [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hc : ∀ u v, c u v = c v u)
    (ht : ∀ u v w, c u w ≤ c u v + c v w)
    (r : V) (m : ℝ) (hmin : ∀ l, IsTour r l → m ≤ pathCost c r l r)
    (I : List V) (hI : 2 ≤ I.length) (hcost : 0 ≤ line c I)
    (t a b s z : ℝ)
    (hcap : ((I.length - 1 : ℕ) : ℝ) * (1 - s - t) ≤ 2 * (1 - t - a - b))
    (hext : ∀ u v w d : ℝ,
      (∀ J : List V, J ≠ [] → (J ++ I).Nodup → (∀ x : V, x ∈ J ++ I) →
        u ≤ line c J + c (J.getLast?.getD r) (I.getLast?.getD r) +
          c (I.headD r) (J.headD r) ∧
        v ≤ line c J + c (J.getLast?.getD r) (I.getLast?.getD r) +
          c (I.getLast?.getD r) (J.headD r) ∧
        w ≤ line c J + c (J.getLast?.getD r) (I.headD r) + c (I.headD r) (J.headD r)) →
      (∀ J K : List V, J ≠ [] → K ≠ [] → (I ++ J ++ K).Nodup →
        (∀ x : V, x ∈ I ++ J ++ K) →
        d ≤ line c J + line c K + c (J.headD r) (I.headD r) + c (I.headD r) (K.headD r) +
          c (J.getLast?.getD r) (I.getLast?.getD r) +
          c (I.getLast?.getD r) (K.getLast?.getD r)) →
      t * u + a * v + b * w + (1 - t - a - b) * d ≤ (1 + s) * (z - line c I)) :
    m ≤ (1 + s) * z := by
  let n : ℝ := (I.length - 1 : ℕ)
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < I.length - 1 by omega)
  have hi : I ≠ [] := by intro he; simp [he] at hI
  have h := hext (m - line c I) (m - 2 * line c I) (m - 2 * line c I)
    (m - 2 * (n - 1) * line c I / n)
    (by
      intro J hj hn' hc'
      obtain ⟨h₁, h₂, h₃⟩ := one_path c hc ht r m hmin I J hi hj hn' hc'
      exact ⟨sub_le_iff_le_add.mpr h₁, sub_le_iff_le_add.mpr h₃, sub_le_iff_le_add.mpr h₂⟩)
    (by
      intro J K hj hk hn' hc'
      have h := interior_paths c hc ht r m hmin I J K hj hk hn' hc'
      rw [sub_le_comm, le_div_iff₀ hn]
      unfold n
      linarith only [h])
  apply le_of_mul_le_mul_left _ hn
  have e := mul_le_mul_of_nonneg_left h hn.le
  have hd : n * (2 * (n - 1) * line c I / n) = 2 * (n - 1) * line c I :=
    mul_div_cancel₀ _ hn.ne'
  have hk := mul_le_mul_of_nonneg_right hcap hcost
  rw [show ((I.length - 1 : ℕ) : ℝ) = n from rfl] at hk
  linear_combination e + hk + (1 - t - a - b) * hd

#print axioms unit_chain_bound
#print axioms interior_paths
#print axioms split_law_iff
#print axioms marked_splits_iff

end RailMixture
