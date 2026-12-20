import CycleReserve
import CoreCycle

/-!
# A sufficient condition on a distribution of cycles

A sample gives a cycle on a subset of the quotient vertices or the empty set.
The cut conditions on the mean edge use give a distribution of forests.
The metric theorem needs no specified forest.
-/

namespace FundamentalMatch

open Finset RailBridge FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

omit [Fintype I] [Fintype F] [Fintype W] [DecidableEq W] [DecidableEq I] in
/-- A cycle uses as many edges as vertices. -/
theorem slots_card (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (htwo : ∀ z ∈ U, ((T ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2) : T.card = U.card := by
  have hmaps : ∀ x ∈ T ×ˢ (univ : Finset Bool), pi (v (x.1,x.2,false)) ∈ U := by
    rintro ⟨i,d⟩ hx
    have h := hT i (mem_product.mp hx).1
    cases d
    · exact h.1
    · exact h.2
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : I × Bool => pi (v (x.1,x.2,false)))
    (s := T ×ˢ (univ : Finset Bool)) (t := U) (fun {x} hx => hmaps x hx)
  rw [sum_congr rfl htwo] at h
  simpa using h

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- The completion theorem gives all the forest frequencies for unequal squares. -/
theorem cycle_lift {R : Type} [Fintype R] (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (U : R → Finset F) (T : R → Finset I)
    (hT : ∀ s, ∀ i ∈ T s, (squareEnds v pi i).1 ∈ U s ∧ (squareEnds v pi i).2 ∈ U s)
    (htwo : ∀ s, ∀ z ∈ U s, ((T s ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2)
    (hcluster : ∀ s, ∀ f : F → F,
      (∀ e ∈ T s, f (squareEnds v pi e).1 = f (squareEnds v pi e).2) →
      ∀ i ∈ U s, ∀ j ∈ U s, f i = f j)
    (hγ : ∀ i, (∑ s, if i ∈ U s then p s else 0) ≤ 2/3)
    (hbalance : (∑ s, p s * ((U s).card : ℝ)) +
      2 * (∑ s, if U s = ∅ then p s else 0) = (2/3) * Fintype.card F)
    (a b : I → ℝ) (ha : ∑ i, a i = (Fintype.card F : ℝ) / 2)
    (hb : ∀ i, b i = (4/3) * a i - (∑ s, if i ∈ T s then p s else 0) / 2)
    (hn : ∀ i, 0 ≤ b i)
    (hcut : ∀ A : Finset F, A.Nonempty → Aᶜ.Nonempty →
      1 ≤ ∑ i, if (squareEnds v pi i).1 ∈ A ↔ (squareEnds v pi i).2 ∈ A then 0 else a i)
    (hc' : ∀ A : Finset F, A.Nonempty → Aᶜ.Nonempty →
      (2 ≤ A.card ∧ 2/3 ≤ ∑ i, if (squareEnds v pi i).1 ∈ A ↔
        (squareEnds v pi i).2 ∈ A then 0 else b i) ∨
      ∀ s, ((T s).filter fun i => ¬ ((squareEnds v pi i).1 ∈ A ↔
        (squareEnds v pi i).2 ∈ A)).card ≤ 2)
    (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c (squareTable v M H L a) := by
  haveI : Nonempty F := ⟨pi r⟩
  obtain ⟨J, _, z, S, hz, hz1, hconn, hf, heq⟩ :=
    cycle_reserve (squareEnds v pi) U T p hp hp1 hT
      (fun s => slots_card (U s) (T s) (hT s) (htwo s)) hcluster hγ hbalance a b ha hb hn hcut hc'
  let w := fun t : J × R => z t.1 * p t.2
  have hsum : ∑ t, w t = 1 := by
    rw [Fintype.sum_prod_type]
    simp [w, ← mul_sum, hp1, hz1]
  have hcover (i : F) :
      (∑ t, w t * if i ∈ U t.2 then (1:ℝ) else 0) ≤ 2/3 := by
    rw [Fintype.sum_prod_type]
    simp only [w, mul_assoc, ← mul_sum, ← sum_mul, hz1, one_mul]
    simpa [← sum_mul, hz1] using hγ i
  have hload (i : I) : (∑ t, w t * ((if i ∈ S t.1 t.2 then (1:ℝ) else 0) +
      (if i ∈ T t.2 then (1:ℝ) else 0) / 2)) = (4/3) * a i := by
    have he := heq i
    rw [Fintype.sum_prod_type]
    simp only [w, mul_assoc, mul_add, mul_div_assoc', sum_add_distrib, ← sum_div, ← mul_sum]
    simp only [Use] at he
    simp only [mul_ite, mul_one, mul_zero, ← sum_mul, hz1, one_mul]
    linarith [hb i]
  refine cycle_forest_law hs hM hH hL hMi hHi he hc hcomm hv hw
    w (fun t => mul_nonneg (hz t.1) (hp t.2)) hsum (fun t => U t.2)
    (fun t => S t.1 t.2) (fun t => T t.2) (fun t => hf t.1 t.2)
    (fun t => hconn t.1 t.2) (fun t => hT t.2) (fun t => htwo t.2)
    a hcover ?_ (fun i => (hload i).le) r c cs cz ct
  intro i d
  rw [hload]
  linarith [hcover (pi (v (i,d,false)))]

#print axioms slots_card
#print axioms cycle_lift

end FundamentalMatch
