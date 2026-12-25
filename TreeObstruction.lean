import TreeSaving
import MarkedCredit

/-!
# A necessary tree price for failure

One distribution bounds the full cost of both colors. The comparison
has mean zero. Each decrease in the mean vertex charges increases
the tree price necessary for failure.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {r : Fin 4 → E} {s k : Fin 4}
    {f : E} {C : V → (E → Bool) → ℝ} {w : E → ℝ}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

theorem BalancedTest.tree_bounds {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y (r k)) (y f))) ρ p x H)
    (hg : Quartic g) (o : Rest u)
    {A T Z : Finset E} {d : E} (hA : insert d T ⊆ A)
    (hT : Connected (interior (rootGraph u g) o) (insert d T))
    (hU : Connected (interior (rootGraph u g) o) (A \ insert d T))
    {J : Type} [Fintype J] {q : J → ℝ} {y : J → E → Bool}
    (hq : q ∈ stdSimplex ℝ J) (hy : ∀ j, Parity g (y j))
    (hm : RootMass s q (fun j => cutState (y j ∘ r)))
    (hsep : sep q y (r k) f = 2/3) (hprice : ∀ v, (∑ j, q j * C v (y j)) ≤ 0)
    (hrate : ∀ a ∈ A, (∑ j, if y j a then q j else 0) =
      if a = d then 0 else if a ∈ T \ Z then 1/2 else 2/3) :
    let G := interior (rootGraph u g) o
    let B := 6 * ρ - ∑ j, q j * ∑ v, C v (y j)
    6 * ρ ≤ B ∧ B + 3 * w d ≤ 5 * fee G w ∅ + fee G w (insert d (T \ Z)) ∧
    (∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ a, a ∈ P ↔ t < w a) →
      6 * (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) +
        (if d ∈ P then 3 else 0) ≤ 5 * (repairRank G ∅ P : ℝ) +
          repairRank G (insert d (T \ Z)) P) ∧
    ∃ (t : ℝ) (P : Finset E), 0 ≤ t ∧ (∀ a, a ∈ P ↔ t < w a) ∧ P.Nonempty ∧
      B * P.card + (if d ∈ P then 3 else 0) ≤ 5 * (repairRank G ∅ P : ℝ) +
        repairRank G (insert d (T \ Z)) P := by
  intro G
  letI : Nonempty (Rest u) := ⟨o⟩
  have hall : Connected G univ := interior_connected (root_quartic u hg) o
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  have hs := h.sparse hc
  have he : (∑ j, q j * ((∑ v, C v (y j)) +
      γ * (2 - 3 * diff (y j (r k)) (y j f)))) = ∑ j, q j * ∑ v, C v (y j) := by
    simp only [mul_add,sum_add_distrib,mul_left_comm (q _) γ,← mul_sum _ _ γ,
      comparison_mean hq y,hsep]
    ring
  have hcount (t : ℝ) (P) (ht : 0 ≤ t) (hp : ∀ a, a ∈ P ↔ t < w a) :=
    hs.tree_rank_bound hall hq hT hA hU hrate ht (P := P) hp
  refine ⟨?_,?_,hcount,?_⟩
  · apply (le_sub_self_iff _).mpr
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_nonpos fun v _ => hprice v
  · choose F hF hle using fun j => repair_over hall h.prices.1 ∅ (y j)
    have hf' := h.floor.alternative hq hy hm (F := F) (fun j b => (hc _).mp (hF j b))
    rw [h.prices.2,he] at hf'
    have hmean := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hle j) (hq.1 j)
    have hfee := tree_fee_bound hall h.prices.1 hq hT hA hU hrate ∅
    have hsav := hs.singleton_fee hall h.prices.1 d
    simp only [empty_union,sum_empty,zero_add,insert_empty_eq,← insert_eq] at hmean hfee
    linarith only [hf',hmean,hfee,hsav]
  obtain ⟨t,P,ht,hp,hne,hle⟩ := h.alternative_rank hall hc hq hy hm
  rw [he] at hle
  exact ⟨t,P,ht,hp,hne,by linarith only [hle,hcount t P ht hp]⟩

/-- The mean repair cost and the mean component count have the same
upper bound in their respective units. The optimum also gives a lower
bound on the cost and on the count at some nonempty level. -/
theorem BalancedTest.tree_obstruction {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y (r k)) (y f))) ρ p x H)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u)
    (hr : Function.Injective r) (hi : univ.image r = star g u) (hf : f ∉ star g u)
    (hC : TightStars g {u} C p x) (hu : C u = fun _ => 0) :
    let G := interior (rootGraph u g) o
    let d := if s = 0 then r k else f
    ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (y : J → E → Bool),
      q ∈ stdSimplex ℝ J ∧ (∀ j, Parity g (y j)) ∧
      RootMass s q (fun j => cutState (y j ∘ r)) ∧
      sep q y (r k) f = 2/3 ∧ (∀ v, (∑ j, q j * C v (y j)) ≤ 0) ∧
      let B := 6 * ρ - ∑ j, q j * ∑ v, C v (y j)
      6 * ρ ≤ B ∧ B + 3 * w d ≤ 5 * fee G w ∅ ∧
      (∀ (t : ℝ) (P : Finset E), 0 ≤ t → (∀ a, a ∈ P ↔ t < w a) →
        6 * (∑ j, q j * ∑ b, (repairRank G (color (y j) b) P : ℝ)) +
          (if d ∈ P then 3 else 0) ≤ 5 * repairRank G ∅ P) ∧
      ∃ (t : ℝ) (P : Finset E), 0 ≤ t ∧ (∀ a, a ∈ P ↔ t < w a) ∧ P.Nonempty ∧
        B * P.card + (if d ∈ P then 3 else 0) ≤ 5 * repairRank G ∅ P := by
  intro G d
  obtain ⟨A,ha,_⟩ := hC.ordinary_pairs hr hi o.property hu
  obtain ⟨T,hT,hU,J,hJ,q,y,hq,hy,hm,hsep,hprice,hrate⟩ :=
    A.tree_rates ha hg hl h6 hn hr hi s k hf o
  have hU' : Connected G (univ \ insert d T) := by
    rwa [← compl_eq_univ_sdiff,show (insert d T)ᶜ = Tᶜ.erase d by
      ext; simp [not_or]]
  have hres := h.tree_bounds hg o (Z := ∅) (subset_univ _) hT hU' hq hy hm hsep hprice
    (by simpa only [mem_univ,forall_true_left,sdiff_empty])
  have hall : Connected G univ := interior_connected (root_quartic u hg) o
  have hrank (P : Finset E) : repairRank G (insert d T) P = 0 :=
    (repairRank_eq_zero_iff hall _ _).mpr (connected_mono hT subset_union_left)
  unfold G d at hrank
  refine ⟨J,hJ,q,y,hq,hy,hm,hsep,hprice,?_⟩
  simpa only [sdiff_empty,hrank,fee_zero hT h.prices.1,Nat.cast_zero,add_zero] using hres

#print axioms BalancedTest.tree_obstruction


/-- Before a removal there is no comparison. A nonzero root test
can omit a most expensive edge. It lies in every nonempty level. -/
theorem BalancedTest.ordinary_tree_obstruction
    (h : BalancedTest g u r s w (fun y => ∑ v, C v y) ρ p x H)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (o : Rest u)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hC : TightStars g {u} C p x) (hu : C u = fun _ => 0) :
    let G := interior (rootGraph u g) o
    (∀ a, 1 + (if s = 0 then 0 else 3 * w a) < 5 * fee G w ∅) ∧
    ∃ (t : ℝ) (P : Finset E), 0 ≤ t ∧ (∀ a, a ∈ P ↔ t < w a) ∧ 4 ≤ P.card ∧
      P.card + (if s = 0 then 0 else 3) < 5 * repairRank G ∅ P := by
  intro G
  obtain ⟨a,ha,hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ e, w e) ≠ 0 by
    rw [h.prices.2]; norm_num)
  obtain ⟨d,_,hmax⟩ := exists_max_image univ w ⟨a,ha⟩
  have hd : 0 < w d := (lt_of_le_of_ne (h.prices.1 a) hne.symm).trans_le (hmax a ha)
  have hc (D) : Connected G D ↔ Away g u D :=
    Iff.trans ⟨away_of_interior,fun h' => h'.interior o⟩ rootGraph_away
  have hd' : d ∉ star g u := by
    obtain ⟨z,hz,_⟩ := (h.sparse hc).cut hd
    change d ∉ star g ((Equiv.optionSubtypeNe u) none)
    rw [← live_root_star]
    unfold G at hz
    rcases he : rootGraph u g d with ⟨_|i,_|j⟩ <;> simp [star,interior,he] at hz ⊢
  have hh : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + 0 * (2 - 3 * diff (y (r 0)) (y d))) ρ p x H := by
    simpa only [zero_mul,add_zero] using h
  obtain ⟨_,_,q,y,_,_,_,_,_,hb,hfee,_,t,P,ht,hp,hne',hlow⟩ :=
    hh.tree_obstruction hg hl h6 hn o hr hi hd' hC hu
  have hρ := h.high
  constructor
  · intro e
    by_cases hs : s = 0
    · rw [if_pos hs] at hfee ⊢
      linarith only [hfee,hb,hρ,h.prices.1 (r 0)]
    rw [if_neg hs] at hfee ⊢
    linarith only [hfee,hb,hρ,hmax e (mem_univ e)]
  have hn' : 4 ≤ Fintype.card (Option (Rest u)) := by
    rwa [Fintype.card_congr (Equiv.optionSubtypeNe u)]
  have hm (v : Rest u) : ∃ a ∈ star (rootGraph u g) (some v),
      ∃ b ∈ star (rootGraph u g) (some v), 2/3 ≤ sep p x a b := by
    rw [live_root_star]
    exact hC.marked v.val (by simpa using v.property)
  have hfour := h.relabel_root.level_four (root_quartic u hg) (root_six u h6) hn' hm o ht hp hne'
  have hp' : d ∈ P := by
    obtain ⟨e,he⟩ := hne'
    exact (hp d).mpr (((hp e).mp he).trans_le (hmax e (mem_univ e)))
  have he : 1 < 6 * ρ - ∑ i, q i * ∑ v, C v (y i) := by linarith only [hρ,hb]
  have hh' := mul_lt_mul_of_pos_right he (show 0 < (P.card : ℝ) by
    exact_mod_cast card_pos.mpr hne')
  rw [one_mul] at hh'
  refine ⟨t,P,ht,hp,hfour,?_⟩
  by_cases hs : s = 0
  · rw [if_pos hs] at hlow ⊢
    split at hlow <;> exact_mod_cast (show (P.card : ℝ) + 0 < 5 * repairRank G ∅ P by
      linarith only [hh',hlow])
  rw [if_neg hs,if_pos hp'] at hlow
  rw [if_neg hs]
  exact_mod_cast (show (P.card : ℝ) + 3 < 5 * repairRank G ∅ P by linarith only [hh',hlow])

#print axioms BalancedTest.ordinary_tree_obstruction
end
end RailBridge.Paired
