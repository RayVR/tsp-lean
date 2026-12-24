import FreeTurn

/-!
# The signs of the prices in each optimal row

A change of colors has a signed sum of coefficients on the pairs
that change their agreement. The price bound after vertex removal
gives a lower bound on that sum. An optimal row gives an upper bound
in terms of its own pairs with different colors.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u v : V} {d e : E}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ} {Y : E → Bool}

variable (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : BalancedTest g u r s w (fun y => ∑ t, C t y) ρ p x H)
    (hi : univ.image r = star g u) (P : PairCharges g u C)
    (hy : Parity g Y) (ho : ∀ e ∈ star g u, Y e = false)
include hg hl h hi P hy ho

/-- Drop one arbitrary edge of the even set from the new repair.
A repair already in the set gives credit at its full price. -/
theorem BalancedTest.switch_row {i : I} (hi' : 0 < p i) (he : Y e = true) :
    let K := color Y true
    let z d := x i d ^^ Y d
    (∑ t, (C t (fun _ => false) - C t Y)) +
      6 * ((∑ f ∈ H i ∩ K, w f) + w e) ≤
      6 * (P.changed Y z + ∑ f ∈ K, w f) := by
  intro K z
  have heK : e ∈ K := mem_filter.mpr ⟨mem_univ _,he⟩
  have hK (f) (hf : f ∈ K) : (g f).1 ≠ u ∧ (g f).2 ≠ u := by
    have hv : f ∉ star g u := fun hh => (by decide : true ≠ false)
      (((mem_filter.mp hf).2 : Y f = true).symm.trans (ho _ hh))
    by_cases h1 : (g f).1 = u
    · exact (hv (by simp [star,h1,Ne.symm (h1 ▸ hl f)])).elim
    exact ⟨h1,fun h2 => hv (by simp [star,h1,h2])⟩
  have hsub := erase_subset e K
  have hspan := even_spans (even_color hy hg true) e
  have hz (f) (hf : f ∉ K) : z f = x i f := by
    have hh : Y f = false := by simpa [K,color] using hf
    simp [z,hh]
  have hrep := transfer_repair hK (h.away i) hz hsub
    (fun _ _ hb => hspan _ fun f hf => hb f (mem_union_left _ hf))
  have hroot : z ∘ r = x i ∘ r := by
    funext j
    have hr : r j ∈ star g u := hi ▸ mem_image_of_mem _ (mem_univ j)
    simp [z,ho _ hr]
  obtain ⟨k,hs,hmin⟩ := h.optimal i hi'
  have hc := hmin z _ ((h.even i).xor hy) hrep (by rw [hroot]; exact hs)
  have hdis : Disjoint (H i \ K) (K.erase e) :=
    disjoint_left.mpr fun _ hf he => (mem_sdiff.mp hf).2 (hsub he)
  rw [sum_union hdis] at hc
  have hprice := P.two_prices hy (h.even i)
  have hprice' := P.three_prices hy (h.even i) (z := z) (Or.inr rfl)
  have hsum := sum_sdiff (f := w) (inter_subset_left (s₁ := H i) (s₂ := K))
  rw [sdiff_inter_self_left] at hsum
  have hadd := add_sum_erase K w heK
  dsimp only [z] at *
  rw [sum_sub_distrib] at hprice ⊢
  linarith only [hc,hprice,hprice',hsum,hadd]

variable {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (h6 : SixCuts g) (hr : Function.Injective r)
    (hC : ∀ t, StarPrice (star g t) (C t)) (h0 : C u = fun _ => 0)
    (hm : ∀ t, ∃ m : Fin 3, ∀ j, j ≠ m → P.a t j ≤ 0)
    {k : Fin 3} (hk : 0 < P.a v k) (hne : Y (P.d v 0) ≠ Y (P.d v k.succ))
include ih h4 hn h6 hr hC h0 hm hk hne

/-- Every free change that crosses a positive pair has signed sum
at least twice the gap. Only pairs with different colors in the
specified row can pay the gap. -/
theorem BalancedTest.free_signs (hf : ∀ d, Y d = true → w d = 0) :
    6 * (6 * ρ - 1) ≤ (∑ t, (C t (fun _ => false) - C t Y)) ∧
    ∀ i, 0 < p i → 6 * ρ - 1 ≤ P.changed Y (fun d => x i d ^^ Y d) := by
  obtain ⟨hv,d,hd,hd',b,hb,hb'⟩ := P.turn_edges hk hne
  have ha := (h.floor.turn_price ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hv hd hd' hb hb').2
  have hz : (∑ f : Keep g v, if Y f.val then w f.val else 0) = 0 := by
    refine sum_eq_zero fun _ _ => ?_
    split
    · next he => exact hf _ he
    rfl
  rw [hz,hf d hd'] at ha
  have hs : 6 * (6 * ρ - 1) ≤ (∑ t, (C t (fun _ => false) - C t Y)) := by
    linarith only [ha,P.changed_mark hm hy hk hne]
  refine ⟨hs,fun i hi' => ?_⟩
  have hc := h.switch_row hg hl hi P hy ho hi' hd'
  have hsum : (∑ f ∈ color Y true, w f) = 0 :=
    sum_eq_zero fun f h => hf f (mem_filter.mp h).2
  have hsum' : (∑ f ∈ H i ∩ color Y true, w f) = 0 :=
    sum_eq_zero fun f h => hf f (mem_filter.mp (mem_inter.mp h).2).2
  dsimp only at hc
  linarith only [hc,hs,hsum,hsum',hf d hd']

/-- No row of positive mass can agree at all the positive pairs
that a free change crosses, if it crosses at least one. -/
theorem BalancedTest.different_mark (hf : ∀ d, Y d = true → w d = 0)
    {i : I} (hi' : 0 < p i) :
    ∃ t, ∃ j : Fin 3, 0 < P.a t j ∧ Y (P.d t 0) ≠ Y (P.d t j.succ) ∧
      x i (P.d t 0) ≠ x i (P.d t j.succ) := by
  have hc := (h.free_signs hg hl hi P hy ho ih h4 hn h6 hr hC h0 hm hk hne hf).2 i hi'
  by_contra! hbad
  have hn : P.changed Y (fun d => x i d ^^ Y d) ≤ 0 := by
    refine sum_nonpos fun t _ => sum_nonpos fun j _ => ?_
    split
    · exact le_rfl
    next hne =>
      split
      · next he =>
          refine le_of_not_gt fun hpos => ?_
          dsimp only at he
          rw [hbad t j hpos hne] at he
          exact hne (by simpa using he)
      exact le_rfl
  linarith only [hc,hn,h.high]

#print axioms BalancedTest.switch_row
#print axioms BalancedTest.free_signs
#print axioms BalancedTest.different_mark

end
end RailBridge.Paired
