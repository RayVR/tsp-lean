import SquareWeights
import RealTourExchange
import BridgeSavings

/-!
# Selection of the squares with weight one half

The price of each square is the difference in cost between its two
pairs of opposite edges. The signs can vary.
-/

namespace FundamentalMatch

open Finset FractionalCuts

theorem square_objective {I W : Type} [Fintype I] [Fintype W] [DecidableEq W]
    (v : (I × Bool × Bool) ≃ W) (M H L : W → W) (c : W → W → ℝ) :
    ∃ w : I → ℝ, (∀ i, w i = ∑ u : Bool × Bool,
        (c (v (i,u)) (L (v (i,u))) - c (v (i,u)) (H (v (i,u)))) / 2) ∧
      ∀ a : I → ℝ,
      objective c (squareTable v M H L a) =
        objective c (table M H L 0) + ∑ i, a i * w i := by
  let f (p : W) := (c p (L p) - c p (H p)) / 2
  refine ⟨fun i => ∑ u : Bool × Bool, f (v (i,u)),fun _ => rfl,fun a => ?_⟩
  have hrow (p) :
      (∑ q, c p q * squareTable v M H L a p q) -
        (∑ q, c p q * table M H L 0 p q) = 2 * (a (v.symm p).1 * f p) := by
    simp only [squareTable,table,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
      Finset.sum_ite_eq',mem_univ,if_true,f]
    ring
  apply sub_eq_iff_eq_add'.mp
  unfold objective
  rw [← mul_sub,← sum_sub_distrib]
  simp_rw [hrow,← mul_sum]
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]
  rw [← Equiv.sum_comp v (fun p => a (v.symm p).1 * f p),Fintype.sum_prod_type]
  simp [mul_sum]

/-- The quotient cut bounds permit simultaneous replacement by
light weights zero and one half. -/
theorem choose_squares {I W F : Type} [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [Nonempty F]
    (v : (I × Bool × Bool) ≃ W) (M H L : W → W) (pi : W → F) (c : W → W → ℝ)
    (k : ℕ) (hk : 3 ≤ k) (a : I → ℝ)
    (ha : ∀ i, 2 * ((k : ℝ)-1) / (k : ℝ)^2 ≤ a i) (hu : ∀ i, a i ≤ 1/2)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      ((univ.filter fun i => 2 * a i = 1).filter fun i =>
        g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 1 →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card) :
    ∃ b : I → ℝ, (∀ i, b i = 0 ∨ b i = 1/2) ∧
      (∀ g : F → Bool, (∃ i j, g i ≠ g j) →
        2 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * b i else 0) ∧
      objective c (squareTable v M H L b) ≤ objective c (squareTable v M H L a) := by
  obtain ⟨w,_,hw⟩ := square_objective v M H L c
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr : 1 - (1 - 2 / (k : ℝ)) ^ 2 = 2 * (2 * ((k : ℝ)-1) / (k : ℝ)^2) := by
    field_simp
    ring
  obtain ⟨K,hK,hcost⟩ := RailBridge.bridgeless_prices (squareEnds v pi) k hk
    (fun i => 2 * a i) w (fun i => hr.le.trans (mul_le_mul_of_nonneg_left (ha i) (by norm_num)))
    (fun i => by change 2 * a i ≤ 1; linarith [hu i]) hcut
  let b : I → ℝ := fun i => if i ∈ K then 1/2 else 0
  refine ⟨b,fun i => by by_cases h : i ∈ K <;> simp [b,h],?_,?_⟩
  · intro g hg
    let P := fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
    have hcard : (2:ℝ) ≤ ((K.filter P).card : ℝ) := by exact_mod_cast hK g hg
    refine hcard.trans_eq ?_
    rw [← sum_boole]
    conv_lhs => rw [show K = univ.filter (fun i => i ∈ K) by simp, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ K <;> simp [b,h]
  rw [hw,hw,add_le_add_iff_left]
  have hs : (∑ i ∈ K, w i) = 2 * ∑ i, b i * w i := by
    conv_lhs => rw [show K = univ.filter (fun i => i ∈ K) by simp, sum_filter]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ K <;> simp [h,b]
  simp only [mul_assoc,← mul_sum] at hcost
  linarith only [hs,hcost]

/-- The lower and upper endpoints suffice for every common weight in the interval. -/
theorem square_interpolate {W : Type} [Fintype W] [DecidableEq W] {M H L : W → W}
    {a b : ℝ} (hba : b ≤ a) (ha : a ≤ 1/2) (u : W) (c : W → W → ℝ)
    (h : ∃ l, TSPRealTours.IsTour u l ∧
      TSPRealTours.pathCost c u l u ≤ 4/3 * objective c (table M H L b))
    (ht : ∃ l, TSPRealTours.IsTour u l ∧
      TSPRealTours.pathCost c u l u ≤ 4/3 * objective c (table M H L (1/2))) :
    ∃ l, TSPRealTours.IsTour u l ∧
      TSPRealTours.pathCost c u l u ≤ 4/3 * objective c (table M H L a) := by
  classical
  by_cases hp : (∑ p, c p (H p)) ≤ ∑ p, c p (L p)
  · obtain ⟨l,hl,hcost⟩ := h
    refine ⟨l,hl,hcost.trans ?_⟩
    rw [objective_table,objective_table]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hp)]
  obtain ⟨l,hl,hcost⟩ := ht
  refine ⟨l,hl,hcost.trans ?_⟩
  rw [objective_table,objective_table]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (le_of_not_ge hp))]

#print axioms choose_squares
end FundamentalMatch
