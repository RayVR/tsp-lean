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

/-- Omit an edge of each color that occurs on the even set.
A repair already in the set gives credit at its full price. -/
theorem BalancedTest.switch_row {i : I} (hi' : 0 < p i) (he : Y e = true)
    {a b : E} (ha : Y a = true) (hb : Y b = true) {L : ℝ}
    (ha' : a ≠ e → L ≤ w a) (hb' : b ≠ e → L ≤ w b) :
    let K := color Y true
    let z d := x i d ^^ Y d
    (∑ t, (C t (fun _ => false) - C t Y)) +
      6 * ((∑ f ∈ H i ∩ K, w f) + w e + diff (x i a) (x i b) * L) ≤
      6 * (P.changed Y z + ∑ f ∈ K, w f) := by
  intro K z
  have heK : e ∈ K := mem_filter.mpr ⟨mem_univ _,he⟩
  have hK (f) (hf : f ∈ K) : (g f).1 ≠ u ∧ (g f).2 ≠ u := by
    have hv : f ∉ star g u := fun hh => (by decide : true ≠ false)
      (((mem_filter.mp hf).2 : Y f = true).symm.trans (ho _ hh))
    by_cases h1 : (g f).1 = u
    · exact (hv (by simp [star,h1,Ne.symm (h1 ▸ hl f)])).elim
    exact ⟨h1,fun h2 => hv (by simp [star,h1,h2])⟩
  obtain ⟨T,hsub,hspan,hw⟩ := opposite_omissions heK
    (mem_filter.mpr ⟨mem_univ a,ha⟩) (mem_filter.mpr ⟨mem_univ b,hb⟩)
    (even_color hy hg true) (Y := Y) (fun _ h => (mem_filter.mp h).2) ha' hb' (x i)
  have hz (f) (hf : f ∉ K) : z f = x i f := by
    have hh : Y f = false := by simpa [K,color] using hf
    simp [z,hh]
  have hrep := transfer_repair hK (h.away i) hz hsub
    (hspan z (.inr rfl))
  have hroot : z ∘ r = x i ∘ r := by
    funext j
    have hr : r j ∈ star g u := hi ▸ mem_image_of_mem _ (mem_univ j)
    simp [z,ho _ hr]
  obtain ⟨k,hs,hmin⟩ := h.optimal i hi'
  have hc := hmin z _ ((h.even i).xor hy) hrep (by rw [hroot]; exact hs)
  have hdis : Disjoint (H i \ K) T :=
    disjoint_left.mpr fun _ hf he => (mem_sdiff.mp hf).2 (hsub he)
  rw [sum_union hdis] at hc
  have hprice := P.two_prices hy (h.even i)
  have hprice' := P.three_prices hy (h.even i) (z := z) (Or.inr rfl)
  have hsum := sum_sdiff (f := w) (inter_subset_left (s₁ := H i) (s₂ := K))
  rw [sdiff_inter_self_left] at hsum
  have hadd := add_sum_erase K w heK
  dsimp only [z] at *
  rw [sum_sub_distrib] at hprice ⊢
  linarith only [hc,hprice,hprice',hsum,hadd,hw]

variable {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (h6 : SixCuts g) (hr : Function.Injective r)
    (hC : ∀ t, StarPrice (star g t) (C t)) (h0 : C u = fun _ => 0)
    (hm : ∀ t, ∃ m : Fin 3, ∀ j, j ≠ m → P.a t j ≤ 0)
    {k : Fin 3} (hk : 0 < P.a v k) (hne : Y (P.d v 0) ≠ Y (P.d v k.succ))
include ih h4 hn h6 hr hC h0 hm hk hne

/-- The change of a positive pair forces a lower bound on
the signed sum. Each optimal row gives a second bound. The
credit for an omitted edge and the credit for repairs add. -/
theorem BalancedTest.switch_signs :
    let K := color Y true
    6 * (6 * ρ - 1) ≤ (∑ t, (C t (fun _ => false) - C t Y)) + 15 * (∑ e ∈ K, w e) ∧
    ∀ i, 0 < p i → ∀ a, 2 * (6 * ρ - 1) ≤ 2 * P.changed Y (fun d => x i d ^^ Y d) +
      3 * (∑ e ∈ K, w e) + 2 * (∑ e ∈ K.erase a, w e) + 2 * (∑ e ∈ K \ H i, w e) := by
  intro K
  obtain ⟨hv,d,hd,hd',b,hb,hb'⟩ := P.turn_edges hk hne
  have hdK : d ∈ K := mem_filter.mpr ⟨mem_univ _,hd'⟩
  have ha := (h.floor.turn_price ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hv hd hd' hb hb' (L := 0) (.inl rfl)).2
  have hw {F T : Finset E} (hs : F ⊆ T) : ∑ e ∈ F, w e ≤ ∑ e ∈ T, w e :=
    sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => h.prices.1 e)
  have hsub : K \ star g v ⊆ K.erase d := fun e he => mem_erase.mpr
    ⟨fun h => (mem_sdiff.mp he).2 (h.symm ▸ hd),(mem_sdiff.mp he).1⟩
  have hs : 6 * (6 * ρ - 1) ≤ (∑ t, (C t (fun _ => false) - C t Y)) + 15 * (∑ e ∈ K, w e) := by
    linarith only [ha,P.changed_mark hm hy hk hne,hw hsub,add_sum_erase K w hdK,h.prices.1 d]
  refine ⟨hs,fun i hi' a => ?_⟩
  obtain ⟨f,hf,he⟩ : ∃ f ∈ K, K.erase f ⊆ K.erase a := by
    by_cases ha : a ∈ K
    · exact ⟨_,ha,Subset.refl _⟩
    rw [erase_eq_of_not_mem ha]
    exact ⟨d,hdK,erase_subset _ _⟩
  have hc := h.switch_row hg hl hi P hy ho hi' (e := f) (mem_filter.mp hf).2
    hd' hd' (L := 0) (fun _ => h.prices.1 _) (fun _ => h.prices.1 _)
  have hh := sum_sdiff (f := w) (inter_subset_right (s₁ := H i) (s₂ := K))
  rw [inter_comm,sdiff_inter_self_left,inter_comm] at hh
  dsimp only at hc
  linarith only [hc,hs,hh,add_sum_erase K w hf,hw he]

/-- No optimal row can agree at every changed positive pair
when the set has small total price after the two credits. -/
theorem BalancedTest.different_mark {F : Finset E} (hF : color Y true ⊆ F)
    {i : I} (hi' : 0 < p i) {a : E}
    (hf : 3 * (∑ e ∈ F, w e) + 2 * (∑ e ∈ F.erase a, w e) + 2 * (∑ e ∈ F \ H i, w e) <
      2 * (6 * ρ - 1)) :
    ∃ t, ∃ j : Fin 3, 0 < P.a t j ∧ Y (P.d t 0) ≠ Y (P.d t j.succ) ∧
      x i (P.d t 0) ≠ x i (P.d t j.succ) := by
  have hc := (h.switch_signs hg hl hi P hy ho ih h4 hn h6 hr hC h0 hm hk hne).2 i hi' a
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
  have hw {S T : Finset E} (hs : S ⊆ T) : ∑ e ∈ S, w e ≤ ∑ e ∈ T, w e :=
    sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => h.prices.1 e)
  linarith only [hc,hn,hf,hw hF,hw (erase_subset_erase a hF),
    hw (sdiff_subset_sdiff hF (Subset.refl (H i)))]

#print axioms BalancedTest.switch_row
#print axioms BalancedTest.switch_signs
#print axioms BalancedTest.different_mark

end
end RailBridge.Paired
