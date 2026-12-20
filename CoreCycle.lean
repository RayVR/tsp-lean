import CircleLaw
import DoubleSlots

/-!
# Cycles on a subset of the quotient vertices

Each sample has two selected slots at each vertex of the cycle.
A fair choice between the two slots determines the heavy side to delete.
The resulting test uses only edge and vertex frequencies in the quotient.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- Cycles with a forest of switches suffice when the mean loads lie in the specified interval.
The collection of cycles can be empty. -/
theorem cycle_forest_law {R : Type} [Fintype R] (w : R → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (U : R → Finset F) (S T : R → Finset I)
    (hforest : ∀ s, ∀ J ⊆ S s, J.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T s, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (J.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : ∀ s, RailBridge.Connected (squareEnds v pi) (S s ∪ T s))
    (hT : ∀ s, ∀ i ∈ T s, (squareEnds v pi i).1 ∈ U s ∧ (squareEnds v pi i).2 ∈ U s)
    (htwo : ∀ s, ∀ z ∈ U s, ((T s ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2)
    (a : I → ℝ)
    (hγ : ∀ x, (∑ s, w s * if x ∈ U s then (1:ℝ) else 0) ≤ 2/3)
    (hlow : ∀ i b, (4/3) * a i - 1/3 +
      (∑ s, w s * if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2 ≤
        ∑ s, w s * ((if i ∈ S s then (1:ℝ) else 0) + (if i ∈ T s then (1:ℝ) else 0) / 2))
    (hhigh : ∀ i, (∑ s, w s * ((if i ∈ S s then (1:ℝ) else 0) +
      (if i ∈ T s then (1:ℝ) else 0) / 2)) ≤ (4/3) * a i)
    (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c (squareTable v M H L a) := by
  have hdis (s : R) (i : I) (hi : i ∈ T s) : i ∉ S s := by
    intro his
    obtain ⟨g, hg, ho⟩ := hforest s {i} (singleton_subset_iff.mpr his) (singleton_nonempty i)
    simp [Finset.filter_singleton, hg i hi] at ho
  have ht := fun s => two_slots (U s) (T s) (hT s) (htwo s)
  choose D hin huniq hpart using fun s => (ht s).2
  let p : R × Bool → ℝ := fun t => w t.1 / 2
  have hsum (f : R → ℝ) : (∑ t, p t * f t.1) = ∑ s, w s * f s := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ => by rw [Fintype.sum_bool]; dsimp [p]; ring
  have hp : ∑ t, p t = 1 := by simpa using (hsum (fun _ => 1)).trans (by simpa using hw1)
  refine circle_law hs hM hH hL hMi hHi he hc hcomm hv hw p
    (fun t => div_nonneg (hw0 t.1) (by norm_num)) hp (fun t => U t.1) (fun t => S t.1)
    (fun t => T t.1) (fun t => D t.1 t.2) a ?_ ?_ ?_ ?_ ?_ ?_ (fun t => hforest t.1)
    (fun t => hconn t.1) (fun t => hT t.1) (fun t => (ht t.1).1) r c cs cz ct
  · exact fun x => (hsum (fun s => if x ∈ U s then 1 else 0)).trans_le (hγ x)
  · intro i b
    have hl := hlow i b
    rw [Fintype.sum_prod_type]
    refine le_trans (b := ∑ s, (w s -
      w s * ((if i ∈ S s then (1:ℝ) else 0) + (if i ∈ T s then (1:ℝ) else 0) / 2) +
      w s * (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2)) ?_ ?_
    · apply le_of_eq
      refine sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ T s
      · have hiff := hpart s (i,b) hi
        by_cases he' : (i,b) ∈ D s true
        · have hno := mt hiff.mp (not_not.mpr he')
          simp [p, hi, hdis s i hi, he', hno]
          split <;> ring
        · simp [p, hi, hdis s i hi, he', hiff.mpr he']
          split <;> ring
      · have hno : ∀ d, (i,b) ∉ D s d := fun d h => hi (hin s d (i,b) h).1
        by_cases hs' : i ∈ S s <;> simp [p, hi, hno, hs'] <;> split <;> ring
    · rw [sum_add_distrib, sum_sub_distrib, ← sum_div, hw1]
      linarith
  · exact fun i => (hsum (fun s =>
        (if i ∈ S s then (1:ℝ) else 0) + (if i ∈ T s then (1:ℝ) else 0) / 2)).trans_le
        (hhigh i)
  · exact fun t x hx => hdis t.1 x.1 (hin t.1 t.2 x hx).1
  · exact fun t x hx => (hin t.1 t.2 x hx).2
  · exact fun t => huniq t.1 t.2

#print axioms cycle_forest_law

end FundamentalMatch
