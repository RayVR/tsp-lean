import GraphTrace

/-!
# The fourth moment on the four edges of a star

Separate the diagonal of the reflection. The remaining matrix on the star
has six free entries. Six squares give the bound on its contribution.
-/

namespace RailBridge.Paired
open Finset Matrix
open scoped Matrix Classical
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

private theorem orthogonal_sum (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (x : E → ℝ) :
    ∑ j, (∑ k, x k * R k j) ^ 2 = ∑ k, x k ^ 2 := by
  have hs' (i j : E) : R i j = R j i := by
    have h := congrFun (congrFun hs i) j
    simpa using h.symm
  have ho (k l : E) : (∑ j, R k j * R l j) = if k = l then 1 else 0 := by
    rw [show (∑ j, R k j * R l j) = (R * R) k l by
      simp only [mul_apply, hs' l]]
    rw [hr]
    rw [one_apply]
  simp only [pow_two, sum_mul, mul_sum]
  rw [show (∑ j, ∑ l, ∑ k, x k * R k j * (x l * R l j)) =
      ∑ k, ∑ l, ∑ j, x k * R k j * (x l * R l j) by
    calc
      _ = ∑ j, ∑ k, ∑ l, x k * R k j * (x l * R l j) := by
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
      _ = ∑ k, ∑ j, ∑ l, x k * R k j * (x l * R l j) := sum_comm
      _ = ∑ k, ∑ l, ∑ j, x k * R k j * (x l * R l j) := by
        apply sum_congr rfl
        intro k _
        rw [sum_comm]]
  rw [show (∑ k, ∑ l, ∑ j, x k * R k j * (x l * R l j)) =
      ∑ k, x k * ∑ l, x l * ∑ j, R k j * R l j by
    simp only [mul_sum, sum_mul]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro j _
    ring]
  simp_rw [ho]
  simp

private theorem restricted_four_le (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (S : Finset E) :
    (∑ i ∈ S, ∑ j ∈ S, (∑ k ∈ S, R i k * R k j) ^ 2) ≤
      ∑ i ∈ S, ∑ k ∈ S, R i k ^ 2 := by
  apply sum_le_sum
  intro i hi
  let x : E → ℝ := fun k => if k ∈ S then R i k else 0
  have hnorm := orthogonal_sum R hs hr x
  have hsub : (∑ j ∈ S, (∑ k ∈ S, R i k * R k j) ^ 2) ≤
      ∑ j, (∑ k ∈ S, R i k * R k j) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
    intro j _ _
    positivity
  refine hsub.trans_eq ?_
  simpa [x] using hnorm

private theorem row_sq_eq_one (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (i : E) : ∑ k, R i k ^ 2 = 1 := by
  have hs' (k : E) : R k i = R i k := by
    have h := congrFun (congrFun hs k) i
    simpa using h.symm
  have h := congrFun (congrFun hr i) i
  simpa [mul_apply, one_apply, hs', pow_two] using h

private theorem entry_abs_le_one (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (i j : E) : |R i j| ≤ 1 := by
  have hterm : R i j ^ 2 ≤ ∑ k, R i k ^ 2 := by
    apply single_le_sum (fun k _ => sq_nonneg (R i k)) (mem_univ j)
  rw [row_sq_eq_one R hs hr i] at hterm
  have habs_sq : |R i j| ^ 2 ≤ 1 := by simpa using hterm
  nlinarith [abs_nonneg (R i j), sq_nonneg (|R i j| + 1)]

private theorem restricted_dot_abs_le_one
    (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (S : Finset E) (i j : E) : |∑ k ∈ S, R i k * R k j| ≤ 1 := by
  have hs' (k : E) : R k j = R j k := by
    have h := congrFun (congrFun hs k) j
    simpa using h.symm
  have hi : (∑ k ∈ S, R i k ^ 2) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_).trans_eq
      (row_sq_eq_one R hs hr i)
    intro k _ _
    positivity
  have hj : (∑ k ∈ S, R j k ^ 2) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_).trans_eq
      (row_sq_eq_one R hs hr j)
    intro k _ _
    positivity
  have hdot := sum_mul_sq_le_sq_mul_sq S (fun k => R i k) (fun k => R j k)
  rw [show (∑ k ∈ S, R i k * R k j) = ∑ k ∈ S, R i k * R j k by
    apply sum_congr rfl
    intro k _
    rw [hs']]
  have hni : 0 ≤ ∑ k ∈ S, R i k ^ 2 := sum_nonneg fun k _ => sq_nonneg (R i k)
  have hnj : 0 ≤ ∑ k ∈ S, R j k ^ 2 := sum_nonneg fun k _ => sq_nonneg (R j k)
  have hsq : (∑ k ∈ S, R i k * R j k) ^ 2 ≤ 1 :=
    hdot.trans (by nlinarith)
  have habs_sq : |∑ k ∈ S, R i k * R j k| ^ 2 ≤ 1 := by simpa using hsq
  nlinarith [abs_nonneg (∑ k ∈ S, R i k * R j k),
    sq_nonneg (|∑ k ∈ S, R i k * R j k| + 1)]

private def zeroed (R : Matrix E E ℝ) (i j : E) : ℝ :=
  if i = j then 0 else R i j

private theorem zeroed_dot_diff
    (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (S : Finset E) (i j : E) :
    |(∑ k ∈ S, zeroed R i k * zeroed R k j) - ∑ k ∈ S, R i k * R k j| ≤
      |R i i| + |R j j| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ k ∈ S, |zeroed R i k * zeroed R k j - R i k * R k j|) ≤
        ∑ k ∈ S, ((if k = i then |R i i| else 0) +
          (if k = j then |R j j| else 0)) := by
      apply sum_le_sum
      intro k hk
      by_cases hki : k = i
      · subst k
        by_cases hij : i = j
        · subst j
          have hentry := entry_abs_le_one R hs hr i i
          simp [zeroed]
          have hsq : R i i * R i i = |R i i| * |R i i| := by
            rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (R i i))]
          nlinarith [abs_nonneg (R i i)]
        · have hentry := entry_abs_le_one R hs hr i j
          simp [zeroed, hij, abs_mul]
          nlinarith [abs_nonneg (R i i), abs_nonneg (R i j)]
      · by_cases hkj : k = j
        · subst k
          have hji : j ≠ i := fun h => hki h
          have hentry := entry_abs_le_one R hs hr i j
          simp [zeroed, hji, abs_mul]
          nlinarith [abs_nonneg (R i j), abs_nonneg (R j j)]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [zeroed, hik, hkj, hki]
    _ ≤ |R i i| + |R j j| := by
      simp only [sum_add_distrib]
      have hi : (∑ k ∈ S, if k = i then |R i i| else 0) ≤ |R i i| := by
        by_cases him : i ∈ S
        · rw [sum_eq_single_of_mem i him]
          simp
          intro b hb hbi
          simp [hbi]
        · rw [sum_eq_zero]
          · positivity
          intro k hk
          by_cases hki : k = i
          · subst k
            exact (him hk).elim
          simp [hki]
      have hj : (∑ k ∈ S, if k = j then |R j j| else 0) ≤ |R j j| := by
        by_cases hjm : j ∈ S
        · rw [sum_eq_single_of_mem j hjm]
          simp
          intro b hb hbj
          simp [hbj]
        · rw [sum_eq_zero]
          · positivity
          intro k hk
          by_cases hkj : k = j
          · subst k
            exact (hjm hk).elim
          simp [hkj]
      linarith

private theorem zeroed_dot_sq_le
    (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (S : Finset E) (i j : E) :
    (∑ k ∈ S, zeroed R i k * zeroed R k j) ^ 2 ≤
      (∑ k ∈ S, R i k * R k j) ^ 2 + 4 * (|R i i| + |R j j|) := by
  let u := ∑ k ∈ S, zeroed R i k * zeroed R k j
  let v := ∑ k ∈ S, R i k * R k j
  let d := |R i i| + |R j j|
  have hv : |v| ≤ 1 := restricted_dot_abs_le_one R hs hr S i j
  have hd : |u - v| ≤ d := zeroed_dot_diff R hs hr S i j
  have hdi := entry_abs_le_one R hs hr i i
  have hdj := entry_abs_le_one R hs hr j j
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd2 : d ≤ 2 := by dsimp [d]; linarith
  have hu : |u| ≤ 3 := by
    calc
      |u| = |(u - v) + v| := congrArg abs (by ring)
      _ ≤ |u - v| + |v| := abs_add _ _
      _ ≤ 3 := by linarith
  have hfactor : u ^ 2 - v ^ 2 ≤ |u - v| * (|u| + |v|) := by
    calc
      u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      _ ≤ |(u - v) * (u + v)| := le_abs_self _
      _ = |u - v| * |u + v| := abs_mul _ _
      _ ≤ |u - v| * (|u| + |v|) := by
        gcongr
        exact abs_add u v
  have hdiff : u ^ 2 - v ^ 2 ≤ 4 * d := by
    calc
      u ^ 2 - v ^ 2 ≤ |u - v| * (|u| + |v|) := hfactor
      _ ≤ d * 4 := by
        gcongr
        linarith
      _ = 4 * d := by ring
  dsimp [u, v, d] at hdiff ⊢
  linarith

private theorem zeroed_four_le
    (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (S : Finset E) (hc : S.card = 4) :
    (∑ i ∈ S, ∑ j ∈ S, (∑ k ∈ S, zeroed R i k * zeroed R k j) ^ 2) ≤
      (∑ i ∈ S, ∑ j ∈ S, (∑ k ∈ S, R i k * R k j) ^ 2) +
        32 * ∑ i ∈ S, |R i i| := by
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((∑ k ∈ S, R i k * R k j) ^ 2 + 4 * (|R i i| + |R j j|)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact zeroed_dot_sq_le R hs hr S i j
    _ = (∑ i ∈ S, ∑ j ∈ S, (∑ k ∈ S, R i k * R k j) ^ 2) +
        32 * ∑ i ∈ S, |R i i| := by
      simp_rw [sum_add_distrib]
      rw [show (∑ i ∈ S, ∑ j ∈ S, 4 * (|R i i| + |R j j|)) =
          (∑ i ∈ S, ∑ j ∈ S, 4 * |R i i|) +
            ∑ i ∈ S, ∑ j ∈ S, 4 * |R j j| by
        simp_rw [mul_add, sum_add_distrib]]
      rw [show (∑ i ∈ S, ∑ j ∈ S, 4 * |R j j|) =
          ∑ j ∈ S, ∑ i ∈ S, 4 * |R j j| by rw [sum_comm]]
      simp only [sum_const, card_attach, nsmul_eq_mul]
      push_cast [hc]
      ring_nf
      rw [← sum_mul]
      ring

omit [Fintype E] in
private theorem four_combinatorial (R : Matrix E E ℝ) (hs : Rᵀ = R)
    (S : Finset E) (hc : S.card = 4) :
    3 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
        then R i k * R k j * (R i l * R l j) else 0) +
      (∑ i ∈ S, ∑ k ∈ S, if i ≠ k then R i k ^ 4 else 0) ≤
        ∑ i ∈ S, ∑ j ∈ S,
          (∑ k ∈ S, zeroed R i k * zeroed R k j) ^ 2 := by
  rw [card_eq_succ] at hc
  obtain ⟨a, T, ha, haS, hT⟩ := hc
  rw [card_eq_three] at hT
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := hT
  subst S
  simp only [mem_insert, mem_singleton, not_or] at ha
  obtain ⟨hab, hac, had⟩ := ha
  have hs' (i j : E) : R i j = R j i := by
    have h := congrFun (congrFun hs i) j
    simpa using h.symm
  have hba : b ≠ a := fun h => hab h.symm
  have hca : c ≠ a := fun h => hac h.symm
  have hda : d ≠ a := fun h => had h.symm
  have hcb : c ≠ b := fun h => hbc h.symm
  have hdb : d ≠ b := fun h => hbd h.symm
  have hdc : d ≠ c := fun h => hcd h.symm
  simp [zeroed, hab, hac, had, hbc, hbd, hcd, hba, hca, hda, hcb, hdb, hdc]
  rw [hs' b a, hs' c a, hs' c b, hs' d a, hs' d b, hs' d c]
  ring_nf
  nlinarith [sq_nonneg (R a c * R b c - R a d * R b d),
    sq_nonneg (R a b * R b c - R a d * R c d),
    sq_nonneg (R a b * R b d - R a c * R c d),
    sq_nonneg (R a b * R a c - R b d * R c d),
    sq_nonneg (R a b * R a d - R b c * R c d),
    sq_nonneg (R a c * R a d - R b c * R b d)]

private theorem square_sum_le
    (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1) (S : Finset E) :
    (∑ i ∈ S, ∑ k ∈ S, R i k ^ 2) ≤
      (∑ i ∈ S, ∑ k ∈ S, if i ≠ k then R i k ^ 2 * (1 - R i k ^ 2) else 0) +
      (∑ i ∈ S, ∑ k ∈ S, if i ≠ k then R i k ^ 4 else 0) +
      ∑ i ∈ S, |R i i| := by
  calc
    _ ≤ ∑ i ∈ S, ∑ k ∈ S,
        ((if i ≠ k then R i k ^ 2 * (1 - R i k ^ 2) else 0) +
          (if i ≠ k then R i k ^ 4 else 0) +
          if i = k then |R i i| else 0) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro k hk
      by_cases hik : i = k
      · subst k
        have hentry := entry_abs_le_one R hs hr i i
        simp
        have hsq : R i i ^ 2 = |R i i| ^ 2 := by simp
        nlinarith [abs_nonneg (R i i)]
      · simp [hik]
        ring_nf
        exact le_rfl
    _ = (∑ i ∈ S, ∑ k ∈ S, if i ≠ k then R i k ^ 2 * (1 - R i k ^ 2) else 0) +
        (∑ i ∈ S, ∑ k ∈ S, if i ≠ k then R i k ^ 4 else 0) +
        ∑ i ∈ S, |R i i| := by
      simp_rw [sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single_of_mem i hi]
      · simp
      intro k hk hki
      simp [hki.symm]

theorem star_four_bound (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (S : Finset E) (hc : S.card = 4) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
        then R i k * R k j * (R i l * R l j) else 0) ≤
      (1/3 : ℝ) * (∑ i ∈ S, ∑ k ∈ S, if i ≠ k then
        R i k ^ 2 * (1 - R i k ^ 2) else 0) +
      12 * (∑ i ∈ S, |R i i|) := by
  let C := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
    if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
    then R i k * R k j * (R i l * R l j) else 0
  let Q := ∑ i ∈ S, ∑ k ∈ S,
    if i ≠ k then R i k ^ 2 * (1 - R i k ^ 2) else 0
  let F := ∑ i ∈ S, ∑ k ∈ S, if i ≠ k then R i k ^ 4 else 0
  let A := ∑ i ∈ S, ∑ j ∈ S,
    (∑ k ∈ S, zeroed R i k * zeroed R k j) ^ 2
  let B := ∑ i ∈ S, ∑ j ∈ S, (∑ k ∈ S, R i k * R k j) ^ 2
  let T := ∑ i ∈ S, ∑ k ∈ S, R i k ^ 2
  let D := ∑ i ∈ S, |R i i|
  have hcomb : 3 * C + F ≤ A := by
    simpa [C, F, A] using four_combinatorial R hs S hc
  have hzero : A ≤ B + 32 * D := by
    simpa [A, B, D] using zeroed_four_le R hs hr S hc
  have hcontract : B ≤ T := by
    simpa [B, T] using restricted_four_le R hs hr S
  have hsquare : T ≤ Q + F + D := by
    simpa [T, Q, F, D] using square_sum_le R hs hr S
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hmain : 3 * C + F ≤ Q + F + 33 * D := by
    linarith
  dsimp [C, Q, D] at hmain hD ⊢
  linarith

#print axioms star_four_bound

end
end RailBridge.Paired
