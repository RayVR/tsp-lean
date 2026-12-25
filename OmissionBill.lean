import OmissionLaw
import TreeBill
import CellExchange
import LevelTrade
import RecolorMean

/-!
# The price of an omission set

After any free connections, the expected cost depends on the two
complementary sets and the cost of a tree. The same bound applies
to the component deficit at each set of paid edges.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {G : E → W × W} {w : E → ℝ} {p : I → ℝ} {y : I → E → Bool}
    {D : Finset E}

/-- Give one color to all of D and a common marginal to the other edges.
No independence is necessary, even after the addition of the free set L. -/
theorem omission_fee (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hp : p ∈ stdSimplex ℝ I) (hz : ∀ d ∈ D, ∀ i, y i d = false)
    (hf : ∀ e, (∑ i, if y i e then p i else 0) = if e ∈ D then 0 else 2/3)
    (L : Finset E) :
    6 * (∑ i, p i * ∑ b, fee G w (L ∪ color (y i) b)) ≤
      2 * fee G w L + 4 * (fee G w (L ∪ D) + fee G w (L ∪ Dᶜ)) := by
  have ht := mean_fee_layer hall hw hp (fun i => color (y i) true) L Dᶜ (α := 1/3) (by
    intro e he
    have eq (i) : (if e ∈ color (y i) true then 0 else p i) =
        p i - if y i e then p i else 0 := by cases h : y i e <;> simp [color,h]
    simp only [eq,sum_sub_distrib,hp.2,hf,if_neg (mem_compl.mp he)]
    norm_num)
  have hb := mean_fee_layer hall hw hp (fun i => color (y i) false) (L ∪ D) Dᶜ
    (α := 2/3) (by
      intro e he
      have eq (i) : (if e ∈ color (y i) false then 0 else p i) =
          if y i e then p i else 0 := by cases h : y i e <;> simp [color,h]
      simp only [eq,hf,if_neg (mem_compl.mp he),le_refl])
  have hu (i) : L ∪ Dᶜ ∪ color (y i) true = L ∪ Dᶜ := by
    apply union_eq_left.mpr
    intro e he
    refine mem_union_right _ (mem_compl.mpr fun h => ?_)
    simp [color,hz e h i] at he
  have hd (i) : L ∪ D ∪ color (y i) false = L ∪ color (y i) false := by
    rw [union_assoc,union_eq_right.mpr (show D ⊆ color (y i) false from
      fun e he => by simp [color,hz e he i])]
  have he : L ∪ D ∪ Dᶜ = univ := by rw [union_assoc,Finset.union_compl,union_eq_right.mpr (subset_univ _)]
  simp only [hu,← sum_mul,hp.2,one_mul] at ht
  simp only [he,union_eq_left.mpr (subset_univ _),fee_zero hall hw,hd,mul_zero,sum_const_zero] at hb
  simp only [Fintype.sum_bool,mul_add,sum_add_distrib]
  linarith only [ht,hb]

theorem omission_rank (hall : Connected G univ)
    (hp : p ∈ stdSimplex ℝ I) (hz : ∀ d ∈ D, ∀ i, y i d = false)
    (hf : ∀ e, (∑ i, if y i e then p i else 0) = if e ∈ D then 0 else 2/3)
    (A : Finset E) :
    6 * (∑ i, p i * ∑ b, (repairRank G (color (y i) b) A : ℝ)) ≤
      2 * (repairRank G ∅ A : ℝ) + 4 * ((repairRank G D A : ℝ) + repairRank G Dᶜ A) := by
  simpa only [empty_union,fee_paid_set hall] using omission_fee hall
    (w := fun e => if e ∈ A then 1 else 0) (fun _ => ite_nonneg zero_le_one le_rfl)
    hp hz hf ∅

variable {g : E → V × V} {M : V → Finset E} {C : V → (E → Bool) → ℝ}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {γ : ℝ} {a b : E}

private theorem PairCharges.omission_mean (P : PairCharges g u C)
    (hp : p ∈ stdSimplex ℝ I) (hz : ∀ d ∈ D, ∀ i, y i d = false)
    (hf : ∀ e, (∑ i, if y i e then p i else 0) = if e ∈ D then 0 else 2/3)
    (hv : ∀ v, (∑ i, p i * C v (y i)) ≤
        ∑ j : Fin 3, if {P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D
          then 2 * P.a v j else 0)
    (hab : γ = 0 ∨ (a ∈ D ∧ b ∉ D) ∨ (a ∉ D ∧ b ∈ D)) :
    (∑ i, p i * ((∑ v, C v (y i)) + γ * (2 - 3 * diff (y i a) (y i b)))) ≤
      ∑ v, ∑ j : Fin 3, if {P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D
          then 2 * P.a v j else 0 := by
  have hzero : γ * (2 - 3 * sep p y a b) = 0 := by
    rcases hab with rfl|⟨ha,hb⟩|⟨ha,hb⟩
    · exact zero_mul _
    · rw [omitted_rate hz hf a b (.inl ha)]
      norm_num [hb]
    rw [omitted_rate hz hf a b (.inr hb)]
    norm_num [ha]
  simp only [mul_add,sum_add_distrib,mul_left_comm (p _) γ,← mul_sum _ _ γ,
    comparison_mean hp y,hzero,add_zero]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun v _ => hv v

/-- Pick the omissions after the prices. The same bound pays for a
comparison across the two sets, with either sign and any coefficient. -/
theorem PairCharges.omission_test
    (P : PairCharges g u C) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    {m : V → Fin 3} (hm : ∀ v, Disjoint (star g v) D → ∀ j, j ≠ m v → P.a v j ≤ 0)
    (hm₀ : s ≠ 0 → M u = {r 0,r s})
    (hm₁ : ∀ v, v ≠ u → M v = {P.d v 0,P.d v (m v).succ})
    (hM : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hd₀ : (star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D))
    (hc : ∀ U, (border (manySplit g id M) U \ D.image Sum.inl).card ≠ 1)
    (hab : γ = 0 ∨ (a ∈ D ∧ b ∉ D) ∨ (a ∉ D ∧ b ∈ D)) (o : Rest u) (hw : ∀ e, 0 ≤ w e) :
    let L := interior (rootGraph u g) o
    let B := ∑ v, ∑ j : Fin 3, if {P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D
          then 2 * P.a v j else 0
    ∃ j z F, testRows g u r s j z F ∧
      (∑ k, (6 * (∑ e ∈ F k, w e) + ((∑ v, C v (z k)) + γ * (2 - 3 * diff (z k a) (z k b))))) ≤
        3 * (2 * fee L w ∅ + 4 * (fee L w D + fee L w Dᶜ) + B) := by
  intro L B
  have hall : Connected L univ := interior_connected (root_quartic u hg) o
  obtain ⟨J,hJ,q,z,hq,he,hroot,hz,hf,hv⟩ :=
    P.omission_law hg hl hr hi hm hm₀ hm₁ hM hd₀ hc
  have hprice := P.omission_mean hq hz hf hv hab
  choose F hF hle using fun j => repair_over hall hw ∅ (z j)
  have ha (j d) : Away g u (color (z j) d ∪ F j) := rootGraph_away.mp (away_of_interior (hF j d))
  obtain ⟨i,x,H,ht,hcost⟩ := hroot.select_test hq he ha w
    (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y a) (y b)))
  have hmean := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hle j) (hq.1 j)
  have hfee := omission_fee hall hw hq hz hf ∅
  simp only [empty_union,sum_empty,zero_add] at hmean hfee
  refine ⟨i,x,H,ht,hcost.trans ?_⟩
  unfold B
  linarith only [hprice,hmean,hfee]

/-- The same omission set must lose at the optimal prices and at some
nonempty level of those prices. Keep the signed charge for each pair. -/
theorem BalancedTest.omission_bounds {ρ : ℝ} {H : I → Finset E}
    (h : BalancedTest g u r s w (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y a) (y b))) ρ p y H)
    (P : PairCharges g u C) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    {m : V → Fin 3} (hm : ∀ v, Disjoint (star g v) D → ∀ j, j ≠ m v → P.a v j ≤ 0)
    (hm₀ : s ≠ 0 → M u = {r 0,r s})
    (hm₁ : ∀ v, v ≠ u → M v = {P.d v 0,P.d v (m v).succ})
    (hM : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (hd₀ : (star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D))
    (hc : ∀ U, (border (manySplit g id M) U \ D.image Sum.inl).card ≠ 1)
    (hab : γ = 0 ∨ (a ∈ D ∧ b ∉ D) ∨ (a ∉ D ∧ b ∈ D)) (o : Rest u) :
    let L := interior (rootGraph u g) o
    let B := ∑ v, ∑ j : Fin 3, if {P.d v 0,P.d v j.succ} ⊆ D ∨ star g v \ {P.d v 0,P.d v j.succ} ⊆ D
          then 2 * P.a v j else 0
    6 * ρ - B ≤ 2 * fee L w ∅ + 4 * (fee L w D + fee L w Dᶜ) ∧
    ∃ (t : ℝ) (A : Finset E), 0 ≤ t ∧ (∀ e, e ∈ A ↔ t < w e) ∧ A.Nonempty ∧
      (6 * ρ - B) * A.card ≤ 2 * (repairRank L ∅ A : ℝ) +
        4 * ((repairRank L D A : ℝ) + repairRank L Dᶜ A) := by
  intro L B
  constructor
  · obtain ⟨i,x,F,ht,hcost⟩ := P.omission_test hg hl hr hi hm hm₀ hm₁ hM hd₀ hc hab o h.prices.1
    linarith only [(h.lower i x F ht).trans hcost]
  letI : Nonempty (Rest u) := ⟨o⟩
  have hall : Connected L univ := interior_connected (root_quartic u hg) o
  have haway (A) : Connected L A ↔ Away g u A :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  obtain ⟨J,hJ,q,z,hq,he,hroot,hz,hf,hv⟩ :=
    P.omission_law hg hl hr hi hm hm₀ hm₁ hM hd₀ hc
  have hprice := P.omission_mean hq hz hf hv hab
  obtain ⟨t,A,ht,hA,hne,hlo⟩ := h.alternative_rank hall haway hq he hroot
  refine ⟨t,A,ht,hA,hne,?_⟩
  have hmul := mul_le_mul_of_nonneg_right hprice (Nat.cast_nonneg (α := ℝ) A.card)
  linarith only [hlo,hmul,omission_rank hall hq hz hf A]

#print axioms omission_fee
#print axioms PairCharges.omission_test
#print axioms BalancedTest.omission_bounds
end
end RailBridge.Paired
