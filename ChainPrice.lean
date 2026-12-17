import CliqueChain

namespace CliqueChain

open CutObjectives FractionalCuts Finset

theorem port_injective {h : ℕ} (i : Fin h) : Function.Injective (port i) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [port] at hab ⊢
  case «0».«2» => exact (ne_of_lt (Fin.castSucc_lt_succ i)) hab
  case «2».«0» => exact (ne_of_gt (Fin.castSucc_lt_succ i)) hab

private theorem tooth_delta_sum {h : ℕ} (u v : City h) :
    (∑ t, delta (tooth t) u v) = if label u = label v then 0 else 2 := by
  simpa [tooth] using fiber_delta_sum label u v

private theorem handle_delta_nonneg {h : ℕ} (u v : City h) :
    0 ≤ ∑ i, delta (handle i) u v :=
  Finset.sum_nonneg fun _ _ => delta_nonneg _ _ _

theorem price_metric (h : ℕ) :
    (∀ u : City h, price u u = 0) ∧
      (∀ u v : City h, u ≠ v → 0 < price u v) ∧
      (∀ u v : City h, price u v = price v u) ∧
      ∀ u v w : City h, price u w ≤ price u v + price v w := by
  classical
  constructor
  · intro u
    simp [price, delta]
  constructor
  · intro u v huv
    rw [price, tooth_delta_sum]
    by_cases hl : label u = label v
    · simp only [hl, if_pos, add_zero]
      rcases u with ⟨i, a⟩ | t <;> rcases v with ⟨j, b⟩ | s
      · simp only [label] at hl
        by_cases hij : i = j
        · subst j
          have hab : a = b := port_injective i hl
          exact False.elim (huv (by simp [hab]))
        · have hterm : delta (handle i) (Sum.inl (i, a)) (Sum.inl (j, b)) = 1 := by
            simp [delta, handle, hij]
          have hle : 1 ≤ ∑ k, delta (handle k) (Sum.inl (i, a)) (Sum.inl (j, b)) := by
            rw [← hterm]
            exact Finset.single_le_sum (fun k _ => delta_nonneg (handle k) _ _)
              (Finset.mem_univ i)
          linarith
      · have hterm : delta (handle i) (Sum.inl (i, a)) (Sum.inr s) = 1 := by
          simp [delta, handle]
        have hle : 1 ≤ ∑ k, delta (handle k) (Sum.inl (i, a)) (Sum.inr s) := by
          rw [← hterm]
          exact Finset.single_le_sum (fun k _ => delta_nonneg (handle k) _ _)
            (Finset.mem_univ i)
        linarith
      · have hterm : delta (handle j) (Sum.inr t) (Sum.inl (j, b)) = 1 := by
          simp [delta, handle]
        have hle : 1 ≤ ∑ k, delta (handle k) (Sum.inr t) (Sum.inl (j, b)) := by
          rw [← hterm]
          exact Finset.single_le_sum (fun k _ => delta_nonneg (handle k) _ _)
            (Finset.mem_univ j)
        linarith
      · simp only [label] at hl
        exact False.elim (huv (congrArg Sum.inr hl))
    · rw [if_neg hl]
      have hn := handle_delta_nonneg u v
      linarith
  constructor
  · intro u v
    simp only [price]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · exact delta_symm (handle i) u v
    · exact delta_symm (tooth i) u v
  · intro u v w
    simp only [price]
    have hh : (∑ i, delta (handle i) u w) ≤
        (∑ i, delta (handle i) u v) + ∑ i, delta (handle i) v w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => delta_triangle (handle i) u v w
    have ht : (∑ i, delta (tooth i) u w) ≤
        (∑ i, delta (tooth i) u v) + ∑ i, delta (tooth i) v w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => delta_triangle (tooth i) u v w
    linarith

private def crossUnit {h : ℕ} (u v : City h) : ℝ :=
  match u, v with
  | Sum.inl (i, a), Sum.inr t => if port i a = t then 1 else 0
  | Sum.inr t, Sum.inl (i, a) => if port i a = t then 1 else 0
  | _, _ => 0

private theorem price_mul_point {h : ℕ} (u v : City h) :
    price u v * point u v = 2 * point u v - crossUnit u v := by
  classical
  rcases u with ⟨i, a⟩ | t <;> rcases v with ⟨j, b⟩ | s
  · by_cases hij : i = j ∧ a ≠ b
    · have hp : port i a ≠ port j b := by
        rintro heq
        exact hij.2 (port_injective i (by simpa [hij.1] using heq))
      rw [price, tooth_delta_sum]
      have hport : port j a ≠ port j b := fun h => hij.2 (port_injective j h)
      simp [point, crossUnit, hij, label, hp, hport, handle, delta]
    · simp [point, crossUnit, hij]
  · by_cases hp : port i a = s
    · rw [price, tooth_delta_sum]
      simp [point, crossUnit, hp, label, handle, delta]
      norm_num
    · simp [point, crossUnit, hp]
  · by_cases hp : port j b = t
    · rw [price, tooth_delta_sum]
      simp [point, crossUnit, hp, label, handle, delta]
      norm_num
    · simp [point, crossUnit, hp]
  · by_cases ho : t ∈ leaves h ∧ s ∈ leaves h ∧ t ≠ s
    · rw [price, tooth_delta_sum]
      have hden : (h : ℝ) + 1 ≠ 0 := by positivity
      simp [point, outer, crossUnit, ho, label, handle, delta, hden]
    · simp [point, outer, crossUnit, ho]

theorem chain_price {h : ℕ} (hh : 1 ≤ h)
    (hrows : ∀ v : City h, ∑ u, point v u = 2) :
    objective price (point (h := h)) = 7 * (h : ℝ) + 2 := by
  classical
  have _hh : 0 < h := hh
  unfold objective
  simp_rw [price_mul_point]
  have htotal : (∑ u : City h, ∑ v, point u v) = 2 * (5 * (h : ℝ) + 1) := by
    calc
      _ = ∑ _u : City h, (2 : ℝ) := Finset.sum_congr rfl fun u _ => hrows u
      _ = (Fintype.card (City h) : ℝ) * 2 := by simp
      _ = 2 * (5 * (h : ℝ) + 1) := by
        simp [City, Tooth]
        ring
  have hcross : (∑ u : City h, ∑ v, crossUnit u v) = 6 * (h : ℝ) := by
    have hpairs : (∑ t : Tooth h, ∑ q : Fin h × Fin 3,
        if port q.1 q.2 = t then (1 : ℝ) else 0) = 3 * (h : ℝ) := by
      rw [Finset.sum_comm]
      simp
      ring
    have hsplit :
        (∑ t : Fin h, ∑ q : Fin h × Fin 3,
            if port q.1 q.2 = Sum.inl t then (1 : ℝ) else 0) +
          (∑ t : Fin (h + 1), ∑ q : Fin h × Fin 3,
            if port q.1 q.2 = Sum.inr t then (1 : ℝ) else 0) = 3 * (h : ℝ) := by
      calc
        _ = ∑ t : Tooth h, ∑ q : Fin h × Fin 3,
            if port q.1 q.2 = t then (1 : ℝ) else 0 :=
          (Fintype.sum_sum_type fun t : Tooth h =>
            ∑ q : Fin h × Fin 3, if port q.1 q.2 = t then (1 : ℝ) else 0).symm
        _ = _ := hpairs
    have hsplit' :
        (∑ t : Fin h, ((Finset.univ.filter fun q : Fin h × Fin 3 =>
            port q.1 q.2 = Sum.inl t).card : ℝ)) +
          (∑ t : Fin (h + 1), ((Finset.univ.filter fun q : Fin h × Fin 3 =>
            port q.1 q.2 = Sum.inr t).card : ℝ)) = 3 * (h : ℝ) := by
      simpa using hsplit
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type, crossUnit]
    simp
    rw [hsplit']
    ring
  simp only [Finset.sum_sub_distrib]
  have hmul : (∑ u : City h, ∑ v, 2 * point u v) =
      2 * ∑ u : City h, ∑ v, point u v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
  rw [hmul]
  rw [htotal, hcross]
  ring

#print axioms price_metric
#print axioms chain_price

end CliqueChain
