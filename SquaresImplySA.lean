import StandardSOS

/-!
Each standard sum-of-squares witness gives a lower-level Sherali–Adams witness.
-/

namespace StandardSOS

open Finset Localizing StandardSA LiteralLifting

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

private def saTruncate (r : ℕ) (y : Finset (Edge V) → ℝ) :
    Finset (Edge V) → ℝ := fun S => if S.card ≤ r then y S else 0

omit [Fintype V] in
private theorem eval_saTruncate {r : ℕ} (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V))
    (hbudget : S.card + N.length ≤ r) :
    eval (saTruncate r y) S N = eval y S N := by
  apply eval_congr
  intro U hU
  unfold saTruncate
  rw [if_pos (hU.trans hbudget)]

omit [Fintype V] in
private theorem eval_insert_saTruncate {r : ℕ} (hr : 1 ≤ r)
    (y : Finset (Edge V) → ℝ)
    (e : Edge V) (S : Finset (Edge V)) (N : List (Edge V))
    (hbudget : S.card + N.length ≤ r-1) :
    eval (saTruncate r y) (insert e S) N = eval y (insert e S) N := by
  apply eval_saTruncate
  have hins := card_insert_le e S
  omega

private theorem degree_eval {r : ℕ} (hr : 1 ≤ r) {y : Finset (Edge V) → ℝ}
    (hy : Feasible r y) (S : Finset (Edge V)) (N : List (Edge V))
    (hbudget : S.card + N.length ≤ r-1) (i : V) :
    ∑ e ∈ incidentEdges i, eval y (insert e S) N = 2 * eval y S N := by
  calc
    (∑ e ∈ incidentEdges i, eval y (insert e S) N) =
        eval (fun U => ∑ e ∈ incidentEdges i, y (insert e U)) S N := by
      rw [eval_sum]
      apply sum_congr rfl
      intro e he
      rw [eval_insert]
    _ = eval (fun U => 2 * y U) S N := by
      apply eval_congr
      intro U hU
      have hUr : U.card ≤ 2 * r - 1 := by omega
      exact hy.degree U hUr i
    _ = 2 * eval y S N := eval_const_mul 2 y S N

private theorem value_sum (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (i : V) :
    ∑ j : V, value y S N i j =
      ∑ e ∈ incidentEdges i, eval y (insert e S) N := by
  rw [← sum_incidentEdges
    (g := fun p : V × V => value y S N p.1 p.2)
    (fun j => SALifting.value_swap y S N j i) (by simp [value])]
  apply sum_congr rfl
  intro e he
  simp [value,ordered,e.2,e.2.asymm]

private theorem cut_value_sum (y : Finset (Edge V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (f : V → Bool) :
    (1 / 2 : ℝ) * ∑ i : V,
        ∑ j ∈ univ.filter (fun j => f i ≠ f j), value y S N i j =
      ∑ e ∈ cutEdges f, eval y (insert e S) N := by
  have hdouble := sum_cutEdges_double
    (f := f) (g := fun p : V × V => value y S N p.1 p.2)
    (fun u v => SALifting.value_swap y S N u v)
  have hleft :
      ∑ p ∈ SubtourSquares.cutEdges f, (1 / 2 : ℝ) * value y S N p.1 p.2 =
        (1 / 2 : ℝ) * ∑ i : V,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), value y S N i j := by
    rw [mul_sum]
    unfold SubtourSquares.cutEdges
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i hi
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases hfj : f i ≠ f j <;> simp [hfj]
  rw [← hleft,hdouble]
  apply sum_congr rfl
  intro e he
  simp [value,ordered,e.2,e.2.asymm]

/-- An order-`r` standard SOS witness gives an order-`r-1` SA witness. -/
theorem to_sa {r : ℕ} (hr : 1 ≤ r) {y : Finset (Edge V) → ℝ}
    (hy : Feasible r y) : StandardSA.Feasible (r-1) (saTruncate r y) := by
  let z := saTruncate r y
  refine {
    normalized := by simp [z,saTruncate,hy.normalized,hr]
    truncated := fun S hS => by
      unfold saTruncate
      rw [if_neg (by omega)]
    test_nonneg := ?_
    box_nonneg := ?_
    box_le := ?_
    degree := ?_
    subtour := ?_ }
  · intro S N hdisj hnodup hbudget
    rw [eval_saTruncate y S N (by omega)]
    exact psd_eval_nonneg hy.psd S N (by omega)
  · intro S N hdisj hnodup hbudget e
    rw [eval_insert_saTruncate hr y e S N hbudget]
    rw [← eval_insert]
    exact psd_eval_nonneg (hy.lower_box_psd e) S N hbudget
  · intro S N hdisj hnodup hbudget e
    rw [eval_insert_saTruncate hr y e S N hbudget,
      eval_saTruncate y S N (by omega)]
    have hnonneg := psd_eval_nonneg (hy.upper_box_psd e) S N hbudget
    rw [eval_sub,eval_insert] at hnonneg
    exact sub_nonneg.mp hnonneg
  · intro S N hdisj hnodup hbudget i
    rw [value_sum z S N i]
    have hsum : ∑ e ∈ incidentEdges i, eval z (insert e S) N =
        ∑ e ∈ incidentEdges i, eval y (insert e S) N := by
      apply sum_congr rfl
      intro e he
      exact eval_insert_saTruncate hr y e S N hbudget
    rw [hsum,degree_eval hr hy S N hbudget i,
      eval_saTruncate y S N (by omega)]
  · intro S N hdisj hnodup hbudget f hf
    rw [cut_value_sum z S N f]
    have hcut : ∑ e ∈ cutEdges f, eval z (insert e S) N =
        ∑ e ∈ cutEdges f, eval y (insert e S) N := by
      apply sum_congr rfl
      intro e he
      exact eval_insert_saTruncate hr y e S N hbudget
    rw [hcut,eval_saTruncate y S N (by omega)]
    have hres := psd_linearResidual_eval_nonneg (hy.subtour_psd f hf) S N hbudget
    unfold subtourResidual at hres
    simp only [one_mul] at hres
    linarith

/-- Standard SOS dominates one lower level of standard Sherali–Adams. -/
theorem exists_sa {r : ℕ} (hr : 1 ≤ r) {y : Finset (Edge V) → ℝ}
    (hy : Feasible r y) :
    ∃ z, StandardSA.Feasible (r-1) z ∧
      StandardSA.projection z = StandardSA.projection y := by
  refine ⟨saTruncate r y,to_sa hr hy,?_⟩
  funext i j
  by_cases hij : i < j
  · rw [StandardSA.projection,value,dif_pos hij]
    calc
      eval (saTruncate r y) (insert ⟨(i,j),hij⟩ ∅) [] =
          eval y (insert ⟨(i,j),hij⟩ ∅) [] :=
        eval_saTruncate (r := r) y _ _ (by simp [hr])
      _ = StandardSA.projection y i j := by
        rw [StandardSA.projection,value,dif_pos hij]
  · by_cases hji : j < i
    · rw [StandardSA.projection,value,dif_neg hij,dif_pos hji]
      calc
        eval (saTruncate r y) (insert ⟨(j,i),hji⟩ ∅) [] =
            eval y (insert ⟨(j,i),hji⟩ ∅) [] :=
          eval_saTruncate (r := r) y _ _ (by simp [hr])
        _ = StandardSA.projection y i j := by
          rw [StandardSA.projection,value,dif_neg hij,dif_pos hji]
    · simp [StandardSA.projection,value,hij,hji]

#print axioms to_sa
#print axioms exists_sa

end

end StandardSOS
