import SquareSwitchTour
import SquareLinear
import JoinRank
import ThirdConnection

/-!
# Tour polytope at the tree marginal

Each signed symmetric cost gives a price for each square.
A common shift by the sum of the absolute prices makes each price nonnegative.
A low-cost connected set of squares contains a subset that gives a tour.
This subset connects the quotient. It contains `n - 1` or more squares.
That minimum number of squares removes the added constant and gives the tour cost bound.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

noncomputable section

/-- The square table with the tree marginal is in the tour polytope. -/
theorem square_tree_hull {I W F : Type} [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W} {pi : W → F}
    (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    (hn : 3 ≤ Fintype.card W) (r : W) :
    squareTable v M H L (fun _ => (2 - 2 / (Fintype.card F : ℝ)) / k) ∈
      convexHull ℝ (TourHull.points r) := by
  letI : Nonempty F := ⟨pi r⟩
  let p : ℝ := (2 - 2 / (Fintype.card F : ℝ)) / k
  have hsymm : ∀ u q, squareTable v M H L (fun _ => p) u q =
      squareTable v M H L (fun _ => p) q u :=
    var_table_symm hM hH hL (fun _ => rfl) (fun _ => rfl)
  apply TourHull.mem_convexHull hn r hsymm
  intro c cs
  obtain ⟨w, hprice⟩ := square_objective v M H L c
  let R : ℝ := ∑ i : I, |w i|
  have hR : 0 ≤ R := sum_nonneg fun i _ => abs_nonneg (w i)
  have hwR : ∀ i : I, 0 ≤ w i + R := fun i => by
    have habs : |w i| ≤ R :=
      single_le_sum (fun j _ => abs_nonneg (w j)) (mem_univ i)
    linarith [neg_abs_le (w i)]
  obtain ⟨T, hT, hTcost⟩ := RailBridge.cheap_connection (squareEnds v pi) k (by omega) ∅
    (fun g hg _ => hcut g hg) (fun i => w i + R) hwR
  rw [empty_union] at hT
  obtain ⟨S, hST, hSp⟩ := square_switch_tour hs hM hH hL hc hv hw T hT hn r
  have hconn : RailBridge.Connected (squareEnds v pi) S := by
    intro g hg x y
    by_contra hxy
    have hsub := square_outer_min hs hMi hHi hv hw hSp.1 g ⟨x,y,hxy⟩
    have hzero : (∑ i : I,
        if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then
          2 * (if i ∈ S then (1 : ℝ) else 0)
        else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hg i hi]
      · simp [hi]
    linarith
  have hrank := RailBridge.connected_rank (S := ∅) (F := S) (by simpa using hconn) id (by simp)
  rw [image_id, card_univ] at hrank
  have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hScard : (Fintype.card F : ℝ) - 1 ≤ (S.card : ℝ) := by
    have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hrank
    rwa [Nat.cast_sub hFpos, Nat.cast_one] at hcast
  have hpI : p * (Fintype.card I : ℝ) = (Fintype.card F : ℝ) - 1 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hF0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsizeR : 2 * (Fintype.card I : ℝ) = (k : ℝ) * (Fintype.card F : ℝ) := by
      exact_mod_cast hsize
    dsimp only [p]
    field_simp [hk0, hF0]
    nlinarith
  have hScost : (∑ i ∈ S, (w i + R)) ≤ p * ∑ i, (w i + R) :=
    (sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hwR i).trans hTcost
  have hSw : (∑ i ∈ S, w i) ≤ p * ∑ i, w i := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_add] at hScost
    have hRbound : p * ((Fintype.card I : ℝ) * R) ≤ (S.card : ℝ) * R := by
      rw [← mul_assoc, hpI]
      exact mul_le_mul_of_nonneg_right hScard hR
    linarith
  obtain ⟨l, hl, ho⟩ := hSp.2.2
  refine ⟨l, hl, ?_⟩
  rw [← ho c cs, hprice, hprice]
  have hSsum : (∑ i : I, (if i ∈ S then (1 : ℝ) else 0) * w i) = ∑ i ∈ S, w i := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hpsum : (∑ i : I, p * w i) = p * ∑ i, w i := (mul_sum univ w p).symm
  rw [hSsum, hpsum]
  linarith

#print axioms square_tree_hull

end
end FundamentalMatch
