import HeightSets

namespace FractionalCuts

open Finset CutObjectives MeasureTheory

theorem step_integral (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn (fun t => if a ≤ t ∧ t < b then (1 : ℝ) else 0) (Set.Ico 0 1) ∧
      (∫ t in Set.Ico (0 : ℝ) 1, if a ≤ t ∧ t < b then (1 : ℝ) else 0) = b - a := by
  have hsubset : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ha.trans ht.1, ht.2.trans_le hb⟩
  have hfinite : volume (Set.Ico a b) < ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico a b) :=
    integrableOn_const.2 (Or.inr hfinite)
  have hfun : (fun t => if a ≤ t ∧ t < b then (1 : ℝ) else 0) =
      (Set.Ico a b).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ico]
  constructor
  · rw [hfun]
    exact (hint.integrable_indicator measurableSet_Ico).integrableOn
  · rw [hfun, integral_indicator measurableSet_Ico, integral_const]
    rw [Measure.restrict_restrict measurableSet_Ico,
      Measure.real_def, Measure.restrict_apply_univ,
      Set.inter_eq_left.mpr hsubset, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    simp

#print axioms step_integral

theorem height_integral {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → V → ℝ) (hs : ∀ a b, x a b = x b a) (z : V → ℝ)
    (hz : ∀ v, z v ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t => cutWeight x (heightSet z t)) (Set.Ico (0 : ℝ) 1) ∧
      (∫ t in Set.Ico (0 : ℝ) 1, cutWeight x (heightSet z t)) =
        objective (fun a b => |z a - z b|) x := by
  have hdelta (a b : V) (hab : z a ≤ z b) (t : ℝ) :
      delta (heightSet z t) a b = if z a ≤ t ∧ t < z b then 1 else 0 := by
    simp only [delta, heightSet, mem_filter, mem_univ, true_and]
    by_cases ha : z a ≤ t
    · by_cases hb : z b ≤ t
      · have htb : ¬t < z b := not_lt.mpr hb
        simp [ha, hb, htb]
      · have htb : t < z b := lt_of_not_ge hb
        simp [ha, hb, htb]
    · by_cases hb : z b ≤ t
      · exact (ha (hab.trans hb)).elim
      · simp [ha, hb]
  have hedge (a b : V) :
      IntegrableOn (fun t => delta (heightSet z t) a b) (Set.Ico (0 : ℝ) 1) ∧
        (∫ t in Set.Ico (0 : ℝ) 1, delta (heightSet z t) a b) = |z a - z b| := by
    by_cases hab : z a ≤ z b
    · have hstep := step_integral (z a) (z b) (hz a).1 hab (hz b).2
      rw [show (fun t => delta (heightSet z t) a b) =
        (fun t => if z a ≤ t ∧ t < z b then 1 else 0) by
          funext t
          exact hdelta a b hab t]
      simpa [abs_of_nonpos (sub_nonpos.mpr hab)] using hstep
    · have hba : z b ≤ z a := le_of_not_ge hab
      have hstep := step_integral (z b) (z a) (hz b).1 hba (hz a).2
      rw [show (fun t => delta (heightSet z t) a b) =
        (fun t => if z b ≤ t ∧ t < z a then 1 else 0) by
          funext t
          exact (delta_symm (heightSet z t) a b).trans (hdelta b a hba t)]
      simpa [abs_of_nonneg (sub_nonneg.mpr hba)] using hstep
  have hcut (t : ℝ) :
      cutWeight x (heightSet z t) =
        1 / 2 * ∑ a, ∑ b, delta (heightSet z t) a b * x a b := by
    rw [← objective_delta hs]
    rfl
  have hsum_int : IntegrableOn
      (fun t => ∑ a, ∑ b, delta (heightSet z t) a b * x a b)
      (Set.Ico (0 : ℝ) 1) := by
    apply integrable_finset_sum univ
    intro a _
    apply integrable_finset_sum univ
    intro b _
    exact (hedge a b).1.mul_const (x a b)
  constructor
  · rw [show (fun t => cutWeight x (heightSet z t)) =
      (fun t => 1 / 2 * ∑ a, ∑ b, delta (heightSet z t) a b * x a b) by
        funext t
        exact hcut t]
    exact hsum_int.const_mul (1 / 2)
  · rw [show (fun t => cutWeight x (heightSet z t)) =
      (fun t => 1 / 2 * ∑ a, ∑ b, delta (heightSet z t) a b * x a b) by
        funext t
        exact hcut t]
    rw [integral_const_mul]
    rw [integral_finset_sum univ]
    · congr 1
      apply sum_congr rfl
      intro a _
      rw [integral_finset_sum univ]
      · apply sum_congr rfl
        intro b _
        rw [integral_mul_const, (hedge a b).2]
      · intro b _
        exact (hedge a b).1.mul_const (x a b)
    · intro a _
      apply integrable_finset_sum univ
      intro b _
      exact (hedge a b).1.mul_const (x a b)

#print axioms height_integral

end FractionalCuts
