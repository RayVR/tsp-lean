import HalfCuts

/-!
# Mass of majority triples

The majority payment has an exact expression in the cut weight and the internal
triple mass. Sparse triple bounds then control its deviation from the set size.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] in
private theorem major_formula (S : Finset V) (v a b : V) :
    major S v a b =
      (if v ∈ S ∧ a ∈ S then 1 else 0) +
      (if v ∈ S ∧ b ∈ S then 1 else 0) +
      (if a ∈ S ∧ b ∈ S then 1 else 0) -
      2 * (if v ∈ S ∧ a ∈ S ∧ b ∈ S then 1 else 0) := by
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [major, hv, ha, hb]

private theorem internal_used (hu : TripleWeights U) (S : Finset V) :
    (∑ v ∈ S, ∑ a ∈ S, used U v a) =
      2 * (S.card : ℝ) - cutWeight (used U) S := by
  have hrow : (∑ v ∈ S, ∑ a, used U v a) = 2 * (S.card : ℝ) := by
    simp_rw [hu.degree]
    simp [mul_comm]
  have hsplit :
      (∑ v ∈ S, ∑ a ∈ S, used U v a) + cutWeight (used U) S =
        ∑ v ∈ S, ∑ a, used U v a := by
    unfold cutWeight crossWeight
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_add_sum_compl S (used U v)
  linarith

private theorem pair_payment (hu : TripleWeights U) (S : Finset V) :
    payment U (fun v a _ => if v ∈ S ∧ a ∈ S then 1 else 0) =
      2 * (S.card : ℝ) - cutWeight (used U) S := by
  rw [← internal_used hu S]
  unfold payment used
  simp only [ite_mul, one_mul, zero_mul]
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]

/-- The majority payment equals a size term minus cut and internal triple terms. -/
theorem major_mass (hu : TripleWeights U) (S : Finset V) :
    payment U (major S) =
      6 * (S.card : ℝ) - 3 * cutWeight (used U) S - 2 * tripleMass U S := by
  have hfirst := pair_payment hu S
  have hsecond :
      payment U (fun v _ b => if v ∈ S ∧ b ∈ S then 1 else 0) =
        2 * (S.card : ℝ) - cutWeight (used U) S := by
    rw [← hfirst]
    unfold payment
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [hu.arms v a b]
  have hthird :
      payment U (fun _ a b => if a ∈ S ∧ b ∈ S then 1 else 0) =
        2 * (S.card : ℝ) - cutWeight (used U) S := by
    rw [← internal_used hu S]
    unfold payment
    simp only [ite_mul, one_mul, zero_mul, ite_and, sum_ite_irrel,
      sum_const_zero, sum_ite_mem, univ_inter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    change joined U a b = used U a b
    rw [hu.joined_eq]
  have htriple :
      payment U (fun v a b =>
        if v ∈ S ∧ a ∈ S ∧ b ∈ S then 1 else 0) = tripleMass U S := by
    unfold payment tripleMass
    simp only [ite_mul, one_mul, zero_mul, ite_and, sum_ite_irrel,
      sum_const_zero, sum_ite_mem, univ_inter]
  let p₁ : V → V → V → ℝ := fun v a _ => if v ∈ S ∧ a ∈ S then 1 else 0
  let p₂ : V → V → V → ℝ := fun v _ b => if v ∈ S ∧ b ∈ S then 1 else 0
  let p₃ : V → V → V → ℝ := fun _ a b => if a ∈ S ∧ b ∈ S then 1 else 0
  let p₄ : V → V → V → ℝ := fun v a b =>
    if v ∈ S ∧ a ∈ S ∧ b ∈ S then 1 else 0
  have hmajor : major S = fun v a b => p₁ v a b + p₂ v a b + p₃ v a b - 2 * p₄ v a b := by
    funext v a b
    exact major_formula S v a b
  rw [hmajor]
  have hpay : payment U (fun v a b => p₁ v a b + p₂ v a b + p₃ v a b - 2 * p₄ v a b) =
      payment U p₁ + payment U p₂ + payment U p₃ - 2 * payment U p₄ := by
    unfold payment
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [hpay]
  change payment U (fun v a _ => if v ∈ S ∧ a ∈ S then 1 else 0) +
      payment U (fun v _ b => if v ∈ S ∧ b ∈ S then 1 else 0) +
      payment U (fun _ a b => if a ∈ S ∧ b ∈ S then 1 else 0) -
      2 * payment U (fun v a b =>
        if v ∈ S ∧ a ∈ S ∧ b ∈ S then 1 else 0) = _
  rw [hfirst, hsecond, hthird, htriple]
  ring

/-- The complementary set reverses the majority indicator. -/
theorem major_compl (S : Finset V) (v a b : V) :
    major Sᶜ v a b = 1 - major S v a b := by
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [major, hv, ha, hb]

omit [DecidableEq V] in
/-- The total triple payment is two times the number of vertices. -/
theorem payment_one (hu : TripleWeights U) :
    payment U (fun _ _ _ => 1) = 2 * (Fintype.card V : ℝ) := by
  unfold payment
  simp only [one_mul]
  change (∑ v, ∑ a, used U v a) = _
  simp_rw [hu.degree]
  simp [mul_comm]

private theorem payment_major_compl (hu : TripleWeights U) (S : Finset V) :
    payment U (major Sᶜ) =
      2 * (Fintype.card V : ℝ) - payment U (major S) := by
  rw [show major Sᶜ = fun v a b => 1 - major S v a b by
    funext v a b
    exact major_compl S v a b]
  have hlinear : payment U (fun v a b => 1 - major S v a b) =
      payment U (fun _ _ _ => 1) - payment U (major S) := by
    unfold payment
    simp only [sub_mul, one_mul, sum_sub_distrib]
  rw [hlinear, payment_one hu]

/-- Sparse triple bounds control the deviation of the majority payment. -/
theorem major_deviation (hu : TripleWeights U) (S : Finset V) (hs : large S) :
    |payment U (major S) / 2 - (S.card : ℝ)| ≤
      3 * slack (used U) S - 1 := by
  change 2 ≤ S.card ∧ 2 ≤ Sᶜ.card at hs
  have hproper : S ≠ univ := by
    intro hS
    simp [hS] at hs
  have hproperC : Sᶜ ≠ univ := by
    intro hS
    have hzero : S = ∅ := by
      rw [← compl_compl S, hS, compl_univ]
    simp [hzero] at hs
  have hsparse := hu.sparse S hs.1 hproper
  have hsparseC := hu.sparse Sᶜ hs.2 hproperC
  have hmass := major_mass hu S
  have hmassC := major_mass hu Sᶜ
  have hpayC := payment_major_compl hu S
  have hcutC := cutWeight_compl (hu.symmetric) S
  have hcard : ((S.card : ℝ) + (Sᶜ.card : ℝ)) = Fintype.card V := by
    exact_mod_cast card_add_card_compl S
  rw [abs_le]
  constructor
  · unfold slack
    linarith
  · unfold slack
    linarith

#print axioms major_mass
#print axioms major_deviation
#print axioms major_compl
#print axioms payment_one

end

end HalfCuts
