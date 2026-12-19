import SquareSwitchTour
import SquareLinear

/-!
# A tour from small light weights and a cut margin

Let n be the number of circles. Each cut of full circles has total light weight of 3 − 3/n or more.
A spanning tree of switches gives the tour bound when each light weight is at most one quarter.
The cost table is symmetric and nonnegative.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F}

omit [DecidableEq I] in
/-- The base cost includes the heavy sides of all squares without a switch. -/
theorem switch_price_bound (v : (I × Bool × Bool) ≃ W) (M H L : W → W)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1/4)
    (c : W → W → ℝ) (hd : ∀ p q, 0 ≤ c p q)
    (w : I → ℝ) (hw : ∀ b, objective c (squareTable v M H L b) =
       objective c (table M H L 0) + ∑ i, b i * w i) :
    objective c (table M H L 0) + ∑ i, 4/3 * a i * max (w i) 0 ≤
      4/3 * objective c (squareTable v M H L a) := by
  let b (i : I) := if w i < 0 then 4 * a i else 0
  have hn (i : I) : 0 ≤ b i ∧ b i ≤ 1 := by
    unfold b
    split <;> constructor <;> linarith [ha i,hu i]
  have hnonneg : 0 ≤ objective c (squareTable v M H L b) := by
    apply mul_nonneg (by norm_num)
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hd x y) ?_
    have := hn (v.symm x).1
    simp only [squareTable,table]
    split_ifs <;> linarith
  rw [hw] at hnonneg
  have heq : (∑ i, 4/3 * a i * max (w i) 0) =
      4/3 * (∑ i, a i * w i) - 1/3 * ∑ i, b i * w i := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : w i < 0
    · simp [b,h,max_eq_right h.le]
      ring
    simp [b,h,max_eq_left (le_of_not_gt h)]
    ring
  rw [hw,heq]
  linarith

omit [Fintype F] [DecidableEq F] in
/-- Charge only switches of positive price to the connection. -/
theorem tree_price_tour
    (hs : Function.Surjective pi) (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (z : I → ℝ)
    (hcap : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) →
      ∃ T : Finset I, RailBridge.Connected (squareEnds v pi) T ∧
        (∑ i ∈ T, p i) ≤ ∑ i, z i * p i)
    (hn : 3 ≤ Fintype.card W) (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p)
    (w : I → ℝ) (hprice : ∀ a, objective c (squareTable v M H L a) =
      objective c (table M H L 0) + ∑ i, a i * w i) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      objective c (table M H L 0) + ∑ i, z i * max (w i) 0 := by
  obtain ⟨T,ht,htp⟩ := hcap (fun i => max (w i) 0) (fun _ => le_max_right _ _)
  obtain ⟨S,hS,hcy⟩ := square_switch_tour hs hM hH hL hc hv hw T ht hn r
  obtain ⟨l,hl,ho⟩ := hcy.2.2
  refine ⟨l,hl,?_⟩
  rw [← ho c cs,hprice]
  refine add_le_add le_rfl ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]
  refine le_trans ?_ htp
  exact le_trans (sum_le_sum fun i _ => le_max_left (w i) 0)
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => le_max_right _ _))

theorem light_tree_four_thirds
    (hs : Function.Surjective pi) (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1/4)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      3 - 3 / (Fintype.card F : ℝ) ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 2 * a i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (hd : ∀ p q, 0 ≤ c p q) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  obtain ⟨w,_,hprice⟩ := square_objective v M H L c
  have hcap (g : F → Bool) (hg : ∃ i j, g i ≠ g j) :
      2 - 2 / (Fintype.card F : ℝ) ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then 4/3 * a i else 0 := by
    have h := hcut g hg
    rw [← sum_filter, ← mul_sum] at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  letI : Nonempty F := ⟨pi r⟩
  have hconn := RailBridge.weighted_connection (squareEnds v pi) ∅ (fun i => 4/3 * a i)
    (fun i => mul_nonneg (by norm_num) (ha i)) (fun g hg _ => hcap g hg)
  simp only [empty_union] at hconn
  obtain ⟨l,hl,hle⟩ := tree_price_tour hs hM hH hL hc hv hw
    (fun i => 4/3 * a i) hconn hn r c cs w hprice
  exact ⟨l,hl,hle.trans (switch_price_bound v M H L a ha hu c hd w hprice)⟩

#print axioms tree_price_tour
#print axioms light_tree_four_thirds

end FundamentalMatch
