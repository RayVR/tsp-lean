import UniformRank.Tours
import UniformRank.Density
import UniformRank.Slice

/-!
# A simultaneous allowance after deletion of the root

Subtract one third of the law on one root state from four thirds of the full law.
The two laws have the same pair means on interior edges.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

omit [Fintype V] [DecidableEq E] in
theorem away_edge {o : V} {e : E}
    (h : (interior g o e).1 ≠ (interior g o e).2) : e ∉ star g none := by
  rcases he : g e with ⟨_|a,_|b⟩ <;> simp [he,star,interior] at h ⊢

/-- The allowance applies to each set of paid edges for the same choice of the root law. -/
theorem root_gain (hn : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hs : SixCuts g) (o : V)
    {p q : EvenColors g → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hq2 : ∀ e d : E, e ≠ d → e ∉ star g none → d ∉ star g none →
      ∑ i, q i * (shade (i.val e) * shade (i.val d)) = 0)
    (hwt : ∀ i, p i = 4/3 * (1 / (Fintype.card (EvenColors g) : ℝ)) - 1/3 * q i)
    (hp : ∀ i, 0 ≤ p i) :
    PartitionBounds (fun _ => interior g o)
      (fun k : EvenColors g × Bool => color k.1.val k.2)
      (fun k => p k.1) (fun _ => 1/4 - 1/786432) := by
  letI : Nonempty V := ⟨o⟩
  intro P l he
  obtain ⟨Q,_,_,_,f,L,hf,hcard,hL,hP⟩ := common_labels (interior g o) P l
    (fun k e h => he k e (.inr h))
  simp only [← hcard]
  rw [sum_const,nsmul_eq_mul]
  by_cases hQ : 2 ≤ Fintype.card Q
  · haveI : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hQ
    obtain ⟨z,hz,hmin,hx⟩ := root_quotient o hf hQ hg hs hn
    have hd (e : Between (interior g o) f) : e.val ∉ star g none :=
      away_edge (o := o) fun h => e.property (congrArg f h)
    refine le_trans
      (tilt_gain (L := L) (p := p) (γ := 2/3) hn hg hs hz.le (root_connections o hg hf)
        (fun e => e.property) hmin hx hq hq1
        (fun e d h => hq2 _ _ (Subtype.val_injective.ne h) (hd e) (hd d))
        le_rfl (by norm_num) (by intro i; rw [hwt]; ring) hp ?_) ?_
    · intro i b e h
      exact hL (i,b) _ _ (he (i,b) e.val (.inl (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · rw [show (1/4 - 2/3/524288 : ℝ) = 1/4 - 1/786432 by norm_num,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      have hB : Fintype.card (Between (interior g o) f) ≤ P.card := by
        unfold Between
        rw [Fintype.card_subtype]
        exact hP
      exact_mod_cast hB
  · have hz (k) : (univ.image (L k)).card - 1 = 0 := by
      have hh := card_le_univ (univ.image (L k))
      omega
    simp only [hz,Nat.cast_zero,mul_zero,sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num)

#print axioms root_gain

/-- The law has a rank bound for every partition of the interior. -/
theorem root_rank (hn : 4 ≤ Fintype.card (Option V))
    (hg : Quartic g) (hs : SixCuts g) (o : V)
    {p q : EvenColors g → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hq2 : ∀ e d : E, e ≠ d → e ∉ star g none → d ∉ star g none →
      ∑ i, q i * (shade (i.val e) * shade (i.val d)) = 0)
    (hwt : ∀ i, p i = 4/3 * (1 / (Fintype.card (EvenColors g) : ℝ)) - 1/3 * q i)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    RankBound (interior g o)
      (fun k : EvenColors g × Bool => color k.1.val k.2)
      (fun k => p k.1) (1/2 - 1/786432) := by
  letI : Nonempty V := ⟨o⟩
  have hpair (e d : E) (hed : e ≠ d)
      (he : (interior g o e).1 ≠ (interior g o e).2)
      (hd : (interior g o d).1 ≠ (interior g o d).2) :
      ∑ i, p i * (shade (i.val e) * shade (i.val d)) = 0 := by
    obtain ⟨_,_,_,hz,_⟩ := even_sign_law hn hg hs
    simp_rw [hwt,sub_mul,mul_assoc, sum_sub_distrib, ← Finset.mul_sum]
    have hu := hz e d hed
    simp only [← Finset.mul_sum] at hu
    rw [hu,hq2 e d hed (away_edge he) (away_edge hd)]
    ring
  rw [show (1/2 - 1/786432 : ℝ) = (↑(393215 : ℕ) : ℝ) / (786432 : ℕ) by norm_num]
  intro α _ h f
  exact rank_of_allowance (k := 786432) (b := 393215)
    (g := interior g o) (p := p) (a := 1/4 - 1/786432) (x := fun i => i.val)
    (by decide) (by decide)
    hp hp1 hpair (by norm_num) (root_gain hn hg hs o hq hq1 hq2 hwt hp) h f

#print axioms root_rank

end
end RailBridge.Paired

/-!
# A price reply from four excluded-state laws

Each law omits one root state and gives equal mass to the other states.
Minimum prices in the four fibers therefore satisfy the root price bound.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ}
    {C : Option V → (E → Bool) → ℝ}

private theorem price_bound_of_triples {z : Fin 4 → ℝ}
    (h : ∀ k, (∑ j, if j = k then 0 else z j) ≤ 0) : PriceBound z := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp +decide [Fin.sum_univ_four] at h0 h1 h2 h3
  refine ⟨by linarith, ?_⟩
  intro i j hi hj hn
  apply or_iff_not_imp_left.mpr
  intro he
  fin_cases i <;> fin_cases j <;> first | contradiction | linarith!

/-- Four excluded-state laws give one admissible root price.
The constant covers the price of any contracted edges. -/
theorem slice_price {o : V} (hg : Quartic g) {q : E → ℝ} (hq : ∀ d, 0 ≤ q d)
    {K : ℝ} (hcost : ∀ H : Finset E, (∑ d ∈ H, w d) ≤ (∑ d ∈ H, q d) + K)
    (hC : ∀ v, StarPrice (star g v) (C v))
    {e : Fin 4 → E} (he : Function.Injective e) (hestar : univ.image e = star g none)
    (p : Fin 4 → EvenColors g → ℝ) (hp : ∀ s x, 0 ≤ p s x)
    (hp1 : ∀ s, ∑ x, p s x = 1)
    (hmass : ∀ s t, ∑ x, (if cutState (x.val ∘ e) = t then p s x else 0) =
      if s = t then 0 else 1 / 3)
    (hpay : ∀ s, ∑ x, p s x *
      (6 * (fee (interior g o) q (color x.val true) +
        fee (interior g o) q (color x.val false)) + ∑ v, C v x.val) ≤ (∑ d, w d) - 6 * K) :
    PriceReply g none w C := by
  let X := EvenColors g
  let state (x : X) := cutState (x.val ∘ e)
  let D (x : X) := 6 * (fee (interior g o) q (color x.val true) +
    fee (interior g o) q (color x.val false)) + ∑ v, C v x.val
  let W := (∑ d, w d) - 6 * K
  let cost (x : X) := D x - W
  have hmass' (s t : Fin 4) : ∑ x, (if state x = t then p s x else 0) =
      if s = t then 0 else 1 / 3 := by
    simpa only [state] using hmass s t
  have havg (s : Fin 4) : ∑ x, p s x * cost x ≤ 0 := by
    have hs := hpay s
    have hs1 := hp1 s
    change ∑ x, p s x * D x ≤ W at hs
    change ∑ x, p s x * (D x - W) ≤ 0
    rw [show (∑ x, p s x * (D x - W)) =
        (∑ x, p s x * D x) - ∑ x, p s x * W by
          simp only [mul_sub, sum_sub_distrib]]
    rw [← Finset.sum_mul, hs1, one_mul]
    exact sub_nonpos.mpr hs
  have hfiber (t : Fin 4) : (univ.filter fun x : X => state x = t).Nonempty := by
    let s : Fin 4 := if t = 0 then 1 else 0
    have hst : s ≠ t := by
      dsimp only [s]
      split
      · rename_i ht
        subst t
        norm_num
      · rename_i ht
        simp [Ne.symm ht]
    have hm := hmass' s t
    rw [if_neg hst] at hm
    have hn : (∑ x, if state x = t then p s x else 0) ≠ 0 := by
      rw [hm]
      norm_num
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hn
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    by_cases hxt : state x = t
    · exact hxt
    · exact (hx (if_neg hxt)).elim
  choose r hr hmin using fun t => exists_min_image (univ.filter fun x : X => state x = t)
    cost (hfiber t)
  have hrstate (t : Fin 4) : state (r t) = t := (mem_filter.mp (hr t)).2
  let z (t : Fin 4) := cost (r t)
  have hweighted (s : Fin 4) :
      (∑ x, p s x * z (state x)) ≤ ∑ x, p s x * cost x := by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (hmin (state x) x (mem_filter.mpr ⟨mem_univ _, rfl⟩)) (hp s x)
  have hgroup (s : Fin 4) :
      (∑ x, p s x * z (state x)) =
        ∑ t, z t * (∑ x, if state x = t then p s x else 0) := by
    symm
    calc
      _ = ∑ t, ∑ x, if state x = t then z t * p s x else 0 := by
        apply sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        split <;> ring
      _ = ∑ x, ∑ t, if state x = t then z t * p s x else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [sum_eq_single (state x)]
        · simp
          ring
        · intro t _ htx
          rw [if_neg (Ne.symm htx)]
        · simp
  have htriple (s : Fin 4) : (∑ t, if t = s then 0 else z t) ≤ 0 := by
    have hle := (hweighted s).trans (havg s)
    rw [hgroup] at hle
    have heval : (∑ t, z t * (∑ x, if state x = t then p s x else 0)) =
        ∑ t, z t * (if s = t then 0 else 1 / 3) := by
      apply sum_congr rfl
      intro t _
      rw [hmass']
    rw [heval] at hle
    have heq : (∑ t, z t * (if s = t then 0 else 1 / 3)) =
        (1 / 3 : ℝ) * ∑ t, if t = s then 0 else z t := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases hts : t = s
      · simp [hts]
      · simp [hts, Ne.symm hts]
        ring
    rw [heq] at hle
    linarith
  have hz : PriceBound z := price_bound_of_triples htriple
  let P (y : E → Bool) := z (cutState (y ∘ e))
  refine ⟨P, ⟨e, he, hestar, z, hz, fun _ => rfl⟩, ?_⟩
  intro y hy
  let t := cutState (y ∘ e)
  have hyr : Even (∑ i, ((r t).val (e i)).toNat) := by
    have h := (r t).property none
    rw [← hestar, sum_image he.injOn] at h
    simpa only [Function.comp_apply] using h
  have hye : Even (∑ i, (y (e i)).toNat) := by
    rw [← hestar, sum_image he.injOn] at hy
    simpa only [Function.comp_apply] using hy
  have hstate : cutState ((r t).val ∘ e) = cutState (y ∘ e) := by
    change state (r t) = t
    exact hrstate t
  obtain ⟨b, hb⟩ := state_flip ((r t).val ∘ e) (y ∘ e) hyr hye hstate
  let Y : E → Bool := fun d => (r t).val d ^^ b
  obtain ⟨H, hH, hfee⟩ := two_fees (interior_connected hg o) hq (r t).val
  refine ⟨Y, H, Parity.flip hg (r t).property b, ?_, ?_, ?_⟩
  · intro d hd
    rw [← hestar] at hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    exact hb i
  · intro k
    have hcolor : color Y k = color (r t).val (k ^^ b) := by
      ext d
      simp only [color, mem_filter, mem_univ, true_and, Y]
      cases b <;> cases k <;> cases (r t).val d <;> decide
    rw [hcolor]
    exact hH _
  · have hCeq : ∀ v, C v Y = C v (r t).val := by
      intro v
      obtain ⟨a, _, _, q, _, hq⟩ := hC v
      rw [hq, hq]
      exact congrArg q (cutState_flip ((r t).val ∘ a) b)
    simp_rw [hCeq]
    change 6 * (∑ d ∈ H, w d) + ∑ v, C v (r t).val ≤ (∑ d, w d) + z t
    have hc : D (r t) = W + z t := by
      simp only [z, cost]
      ring
    dsimp only [D,W] at hc
    linarith only [hc,hfee,hcost H]

#print axioms slice_price

end
end RailBridge.Paired

/-!
# Omit any one of the four root states

Average three conditional laws. This preserves the price at each nonroot
vertex. Each surviving state has mass one third.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ} {C : Option V → (E → Bool) → ℝ}

private theorem triple_average {I : Type} [Fintype I] (s : Fin 4)
    (q : Fin 4 → I → ℝ) (F : I → ℝ) (b : ℝ)
    (h : ∀ u, ∑ i, q u i * F i = b) :
    ∑ i, ((∑ u ∈ univ.erase s, q u i) / 3) * F i = b := by
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← sum_div,sum_comm]
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  norm_num

theorem omit_state (hg : Quartic g) (hs : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V))
    {e : Fin 4 → E} (he : Function.Injective e) (hestar : univ.image e = star g none)
    (h0 : C none = fun _ => 0) {t : ℝ} (ht : StarPriceSum g C t) :
    ∃ p q : Fin 4 → EvenColors g → ℝ,
      (∀ s i, 0 ≤ p s i) ∧ (∀ s, ∑ i, p s i = 1) ∧
      (∀ s j, ∑ i, (if cutState (i.val ∘ e) = j then p s i else 0) =
        if s = j then 0 else 1 / 3) ∧
      (∀ s, ∑ i, p s i * ∑ v, C v i.val = t / 4) ∧
      (∀ s i, 0 ≤ q s i) ∧ (∀ s, ∑ i, q s i = 1) ∧
      (∀ s a d, a ≠ d → a ∉ star g none → d ∉ star g none →
        ∑ i, q s i * (shade (i.val a) * shade (i.val d)) = 0) ∧
      (∀ s i, p s i = 4/3 * (1 / (Fintype.card (EvenColors g) : ℝ)) - 1/3 * q s i) := by
  let q (s : Fin 4) (i : EvenColors g) :=
    if cutState (i.val ∘ e) = s then 4 / (Fintype.card (EvenColors g) : ℝ) else 0
  let p (s : Fin 4) (i : EvenColors g) := (∑ u ∈ univ.erase s, q u i) / 3
  have hq (s i) : 0 ≤ q s i := by unfold q; split <;> positivity
  have hq1 (s) : ∑ i, q s i = 1 := (slice_sign_law hg hs hn e he hestar s).1
  have hp (s i) : p s i = (if cutState (i.val ∘ e) = s then 0 else
      4 / (Fintype.card (EvenColors g) : ℝ)) / 3 := by
    simp [p,q,Finset.sum_ite_eq]
  refine ⟨p,q,fun s i => div_nonneg (sum_nonneg fun u _ => hq u i) (by norm_num),
    ?_,?_,?_,hq,hq1,fun s => (slice_sign_law hg hs hn e he hestar s).2.1,?_⟩
  · intro s
    simpa only [mul_one] using triple_average s q (fun _ => 1) 1 (by simpa only [mul_one] using hq1)
  · intro s j
    rw [show (∑ i, if cutState (i.val ∘ e) = j then p s i else 0) =
        ∑ i, if s = j then 0 else q j i / 3 by
      apply sum_congr rfl
      intro i _
      rw [hp]
      unfold q
      by_cases hy : cutState (i.val ∘ e) = j
      · rw [if_pos hy, if_pos hy,hy]
        by_cases hy' : s = j
        · simp [hy']
        · simp [hy',Ne.symm hy']
      · simp [hy]]
    by_cases hsj : s = j
    · simp [hsj]
    · simp only [if_neg hsj, ← sum_div, hq1]
  · exact fun s => triple_average s q (fun i => ∑ v, C v i.val) (t / 4)
      (fun u => (slice_sign_law hg hs hn e he hestar u).2.2 C t h0 ht)
  · intro s i
    rw [hp]
    unfold q
    split <;> ring

#print axioms omit_state

/-- The price test permits a coefficient strictly below three on the minimum
tree price, including every allowed charge at the nonroot vertices. -/
theorem strict_tree_reply (hn : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hs : SixCuts g) (hw : ∀ d, 0 ≤ w d)
    (hC : ∀ v, StarPrice (star g v) (C v)) (h0 : C none = fun _ => 0)
    (o : V) {t : ℝ} (ht : StarPriceSum g C t)
    (hle : (3 - 1/131072) * fee (interior g o) w ∅ + t / 4 ≤ ∑ d, w d) :
    PriceReply g none w C := by
  letI : Nonempty V := ⟨o⟩
  obtain ⟨e,he,hestar⟩ := number_star _ (hg.degree none)
  obtain ⟨p,q,hp,hp1,hm,hsite,hq,hq1,hq2,hwq⟩ :=
    omit_state hg hs hn he hestar h0 ht
  refine slice_price (o := o) (K := 0) hg hw (by simp) hC he hestar p hp hp1 hm ?_
  intro s
  have hf := rank_fee (x := fun i : EvenColors g => i.val)
    (z := 1/2 - 1/786432) (interior_connected hg o) hw (hp s)
    (by norm_num) (root_rank hn hg hs o (hq s) (hq1 s) (hq2 s) (hwq s) (hp s) (hp1 s))
  simp only [mul_add (p s _) (6 * _) _, sum_add_distrib, hsite]
  simp_rw [mul_left_comm (p s _) 6, ← Finset.mul_sum]
  linarith only [hf,hle]

#print axioms strict_tree_reply

end
end RailBridge.Paired
