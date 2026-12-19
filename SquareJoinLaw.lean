import SquareOddLift
import SquareTreeHull
import LiftPrice
import FactorOptimum

/-!
# Parity corrections on a regular quotient

A different capacity can apply to each connected set of squares.
Only sets with an odd cut count impose requirements on that cut.
The price estimate uses the mean capacity of each edge.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- The parity correction can depend on the choice of connection. -/
theorem square_join_law (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    {R : Type} [Fintype R] (w : R → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (T : R → Finset I) (hT : ∀ s, RailBridge.Connected (squareEnds v pi) (T s))
    (b : ℝ) (hb : b ≤ 2 / (k : ℝ))
    (hmean : ∀ i, (∑ s, w s * if i ∈ T s then (1:ℝ) else 0) ≤ b)
    (u : R → I → ℝ) (hu : ∀ s i, 0 ≤ u s i) (hu' : ∀ s i, u s i ≤ 1/2)
    (hodd : ∀ s, ∀ g : F → Bool,
      Odd ((T s).filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card →
      1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then u s i else 0)
    (a : I → ℝ)
    (ha : ∀ i, (2 - 2 / (Fintype.card F : ℝ)) / k + b + (∑ s, w s * u s i) ≤ 4 * a i)
    (ha' : ∀ i, 4 * a i ≤ (2 - 2 / (Fintype.card F : ℝ)) / k + b + 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let p := (2 - 2 / (Fintype.card F : ℝ)) / k
  let j (i : I) := 4 * a i - (p + b)
  obtain ⟨q,hq,hq',hqmean⟩ := increase_join w hw1 u hu' j
    (fun i => by unfold j p; linarith [ha' i]) (fun i => by unfold j p; linarith [ha i])
  let h (i : I) := ∑ e, c (v (i,e,false)) (v (i,e,true))
  let l (i : I) := ∑ e, c (v (i,false,e)) (v (i,true,e))
  let m := (∑ x, c x (M x)) / 2
  let f := fun x : I → ℝ => m + ∑ i, ((1 - x i) * h i + x i * l i)
  have hx (x) : objective c (squareTable v M H L x) = f x :=
    square_pair_cost v M H L hv hw x c cs
  have cn (x y : W) : 0 ≤ c x y := by linarith [cs x y,cz x,ct x y x]
  have hl (i : I) : 0 ≤ l i := sum_nonneg fun _ _ => cn _ _
  have hH0 : 0 ≤ ∑ i, h i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => cn _ _
  let price (s : R) := m + (1-b/2) * (∑ i, h i) + (∑ i ∈ T s, l i)/2 + f (q s)/2
  have hprice : f (fun _ => p) + 2 * (∑ s, w s * price s) ≤ 4 * f a :=
    lift_price p b a h l j hl (fun i => by unfold j; ring) w hw1 T q hmean hqmean m
  obtain ⟨s,hs'⟩ := AverageRepair.exists_le_weighted_average (f := price) hw0 hw1
  have ho (g : F → Bool)
      (hg : Odd ((T s).filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card) :
      1 ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then q s i else 0 := by
    exact (hodd s g hg).trans (sum_le_sum fun i _ => by split; exact hq s i; exact le_rfl)
  obtain ⟨L₂,h₂,hcost₂⟩ := square_odd_lift hs hM hH hL hMi hHi he hc hcomm hv hw
    k (by omega) hcut hsize id (T s) (hT s) (q s) (fun i => (hu s i).trans (hq s i))
    (hq' s) ho r c cs cz ct
  rw [hx] at hcost₂
  have h2 : pathCost c r L₂ r ≤ price s := by
    apply hcost₂.trans
    exact add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by simp only [div_eq_mul_inv] at hb ⊢; linarith only [hb] : 1 - 1/(k:ℝ) ≤ 1 - b/2) hH0))
        le_rfl) le_rfl
  obtain ⟨_,⟨_,_,L₁,h₁,hcost₁⟩,hle⟩ := minimum_of_mixture
    (square_tree_hull hs hM hH hL hMi hHi hc hv hw k hk hcut hsize hn r) c
  have h1 : pathCost c r L₁ r ≤ f (fun _ => p) := (hcost₁ c cs).symm.trans_le (hle.trans_eq (hx _))
  have h12 : pathCost c r L₁ r + 2 * pathCost c r L₂ r ≤ 4 * f a :=
    (add_le_add h1 (mul_le_mul_of_nonneg_left (h2.trans hs') (show (0:ℝ) ≤ 2 by norm_num))).trans
      hprice
  rw [hx]
  have either (x y t : ℝ) (h : x + 2*y ≤ 4*t) : x ≤ 4/3*t ∨ y ≤ 4/3*t := by
    by_contra! h'
    linarith only [h,h'.1,h'.2]
  rcases either _ _ _ h12 with hh | hh
  · exact ⟨L₁,h₁,hh⟩
  exact ⟨L₂,h₂,hh⟩

#print axioms square_join_law

/-- The even sets need no capacity for parity correction on the quotient. -/
theorem square_even_mass (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    {R : Type} [Fintype R] (w : R → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (T : R → Finset I) (hT : ∀ s, RailBridge.Connected (squareEnds v pi) (T s))
    (hmean : ∀ i, (∑ s, w s * if i ∈ T s then (1:ℝ) else 0) ≤ 2 / (k : ℝ))
    (A : Finset R) (heven : ∀ s ∈ A, ∀ g : F → Bool,
      Even ((T s).filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (t : ℝ) (hA : t ≤ ∑ s ∈ A, w s) (a : I → ℝ)
    (ha : ∀ i, (5 - 2 / (Fintype.card F : ℝ) - t) / (4 * k) ≤ a i)
    (ha' : ∀ i, 4 * a i ≤ (4 - 2 / (Fintype.card F : ℝ)) / k + 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  classical
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  let u (s : R) (_ : I) := if s ∈ A then (0:ℝ) else 1 / k
  refine square_join_law hs hM hH hL hMi hHi he hc hcomm hv hw k hk hcut hsize w hw0 hw1
    T hT _ le_rfl hmean u ?_ ?_ ?_ a ?_ ?_ hn r c cs cz ct
  · intro s i
    unfold u
    split <;> positivity
  · intro s i
    unfold u
    split
    · norm_num
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · intro s g hodd
    have hsn : s ∉ A := fun h => (Nat.not_even_iff_odd.mpr hodd) (heven s h g)
    obtain ⟨i,hi⟩ := card_pos.mp hodd.pos
    have hg : ∃ x y, g x ≠ g y := ⟨_,_,(mem_filter.mp hi).2⟩
    rw [← sum_filter]
    simp only [u, hsn, if_false, sum_const, nsmul_eq_mul]
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hp,one_mul]
    exact Nat.cast_le.mpr (hcut g hg)
  · intro i
    have heq : (∑ s, w s * u s i) = (1 - ∑ s ∈ A, w s) / k := by
      have h : ∀ s, w s * u s i = (w s - if s ∈ A then w s else 0) / k := by
        intro s
        by_cases h : s ∈ A <;> simp [h,u,div_eq_mul_inv]
      simp_rw [h,← sum_div,sum_sub_distrib,hw1,sum_ite_mem,univ_inter]
    rw [heq]
    have hi := ha i
    rw [div_le_iff₀ (by positivity), mul_left_comm] at hi
    rw [← add_div,← add_div,div_le_iff₀ hp]
    linarith
  intro i
  rw [← add_div]
  convert ha' i using 2
  ring

#print axioms square_even_mass

end FundamentalMatch
