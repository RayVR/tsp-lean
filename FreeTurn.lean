import RemovalTurn

/-!
# A price inequality at each turn of one even set

The same test and prices apply at every nonroot vertex.
If an even set of free edges changes a pair with positive price,
it must change a pair with positive price at a different vertex.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v u : V} {d b : E} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {r : Fin 4 → E} {s : Fin 4} {δ : ℝ} {Y : E → Bool}

omit [Fintype V] in
private theorem turn_order (hg : Quartic g)
    (hy : Parity g Y) (ho : ∀ e ∈ star g u, Y e = false)
    (hd : d ∈ star g v) (hd' : Y d = true) (hb : b ∈ star g v) (hb' : Y b = false) :
    ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = star g v ∧
      (∀ i, Y (p i) = decide (i = 2 ∨ i = 3)) ∧
      ((∃ e ∈ star g v, e ∈ star g u) → p 0 ∈ star g u) := by
  obtain ⟨c,hc,hc',hroot⟩ : ∃ c ∈ star g v, Y c = false ∧
      ((∃ e ∈ star g v, e ∈ star g u) → c ∈ star g u) := by
    by_cases h : ∃ e ∈ star g v, e ∈ star g u
    · obtain ⟨c,hc,hu⟩ := h
      exact ⟨c,hc,ho _ hu,fun _ => hu⟩
    exact ⟨b,hb,hb',fun hh => (h hh).elim⟩
  obtain ⟨q,hq,hi,h0,h1⟩ := order_marks _ (hg.degree v) hc hd (by
    rintro rfl; simp [hd'] at hc')
  have hpar := hy v
  rw [← hi,sum_image hq.injOn,Fin.sum_univ_four,h0,h1,hc',hd'] at hpar
  have h23 : Y (q 2) ≠ Y (q 3) := by
    revert hpar
    generalize Y (q 2) = a
    generalize Y (q 3) = b
    cases a <;> cases b <;> decide
  obtain ⟨π,hπ,hπ0⟩ : ∃ π : Equiv.Perm (Fin 4),
      (∀ i, Y (q (π i)) = decide (i = 2 ∨ i = 3)) ∧ π 0 = 0 := by
    cases h2 : Y (q 2) <;> cases h3 : Y (q 3)
    · exact (h23 (h2.trans h3.symm)).elim
    · refine ⟨Equiv.swap 1 2,?_,by decide⟩
      intro i
      fin_cases i <;> simp +decide [Equiv.swap_apply_def,h0,h1,hc',hd',h2,h3]
    · refine ⟨Equiv.swap 1 3,?_,by decide⟩
      intro i
      fin_cases i <;> simp +decide [Equiv.swap_apply_def,h0,h1,hc',hd',h2,h3]
    exact (h23 (h2.trans h3.symm)).elim
  exact ⟨q ∘ π,hq.comp π.injective,by
    rw [← image_image,image_univ_of_surjective π.surjective,hi],hπ,
    by simpa only [Function.comp_apply,hπ0,h0] using hroot⟩

variable {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (h : TestFloor g u r s w (fun y => ∑ t, C t y) δ)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hC : ∀ t, StarPrice (star g t) (C t)) (h0 : C u = fun _ => 0)
    (P : PairCharges g u C) (hm : ∀ t, ∃ m : Fin 3, ∀ j, j ≠ m → P.a t j ≤ 0)
    (hy : Parity g Y) (ho : ∀ e ∈ star g u, Y e = false)
include ih h4 hn hg hl h6 h hr hi hC h0 P hm hy ho

/-- The two arms of a turn can have positive prices.
Only the other edges of the change enter the upper bound. -/
theorem TestFloor.turn_price (hv : v ≠ u)
    (hd : d ∈ star g v) (hd' : Y d = true) (hb : b ∈ star g v) (hb' : Y b = false) {L : ℝ}
    (hL : L = 0 ∨ ∃ t, t ≠ v ∧ ∃ d q b, d ∈ star g t ∧ q ∈ star g t ∧ b ∈ star g t ∧
      d ≠ q ∧ Y d = true ∧ Y q = true ∧ Y b = false ∧
      (d ∉ star g v → L ≤ w d) ∧ (q ∉ star g v → L ≤ w q)) :
    (3 * δ + 2 * max (w d) L + 8 * L ≤ C v (fun _ => false) + 2 * C v Y +
      10 * (∑ e ∈ color Y true \ star g v, w e) +
      3 * ∑ t : Rest v, ∑ j : Fin 3, if Y (P.d t.val 0) = Y (P.d t.val j.succ)
        then 0 else max 0 (P.a t.val j)) ∧
    6 * δ + 12 * L ≤ 2 * (C v (fun _ => false) + 2 * C v Y) +
      (∑ t, (C t (fun _ => false) - C t Y)) +
      15 * (∑ e ∈ color Y true \ star g v, w e) + 3 * w d := by
  obtain ⟨p,hp,hpv,ht,hroot⟩ := turn_order hg hy ho hd hd' hb hb'
  let t : Rest v := ⟨u,hv.symm⟩
  obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg h4) hp hpv
  have hf (i) (he : a i = t) : i = 0 := by
    have hu := (ha.incident i t).mpr he
    have hv' (k) : p k ∈ star g v := hpv ▸ mem_image_of_mem _ (mem_univ k)
    exact hp (card_le_one.mp (h6.simple hg h4 v u hv) _ (mem_inter.mpr ⟨hv' i,hu⟩) _
      (mem_inter.mpr ⟨hv' _,hroot ⟨p i,hv' i,hu⟩⟩))
  obtain ⟨Z,_,hz⟩ := (hC v).read hp hpv
  have hc := ha.turn_bound hl hf h hz P hm (ha.smaller_prices ih h4 hn hg hl h6 t)
    (ha.quartic hl hg h6) hr hi hC h0 hy ht ho hL
  have he := hz Y (hy v)
  have he' := hz (fun _ => false) (by simp)
  have hstate : cutState (Y ∘ p) = 1 := by simp [cutState,ht]
  rw [hstate] at he
  change C v (fun _ => false) = Z 0 at he'
  have hcost : leastArm a t (w ∘ p) ≤ w d ∧ w d ≤ max (w (p 2)) (w (p 3)) := by
    have hmin : leastArm a t (w ∘ p) ≤ min (w (p 2)) (w (p 3)) := by
      unfold leastArm
      split <;> exact min_le_right _ _
    rw [← hpv] at hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    rw [ht,decide_eq_true_eq] at hd'
    rcases hd' with rfl|rfl
    · exact ⟨hmin.trans (min_le_left _ _),le_max_left _ _⟩
    exact ⟨hmin.trans (min_le_right _ _),le_max_right _ _⟩
  have hsp : 2 * leastArm a t (w ∘ p) ≤ spare a t (w ∘ p) := spare_min (fun _ => h.nonneg _)
  have hkeep : (∑ e : Keep g v, if Y e.val then w e.val else 0) =
      ∑ e ∈ color Y true \ star g v, w e := by
    rw [← sum_filter]
    refine sum_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (by intros; rfl)
    · intro e he
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,
        by simp [star,e.property]⟩
    intro e he
    obtain ⟨he,he'⟩ := mem_sdiff.mp he
    have he₁ : (g e).1 ≠ v := fun h => he' (by simp [star,h,Ne.symm (h ▸ hl e)])
    have he₂ : (g e).2 ≠ v := fun h => he' (by simp [star,h,he₁])
    exact ⟨⟨e,he₁,he₂⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,rfl⟩
  rw [hkeep] at hc
  have ha := le_abs_self (max (w (p 2)) (w (p 3)) - L)
  have hq : max (w d) L ≤ |max (w (p 2)) (w (p 3)) - L| + L :=
    max_le (by linarith only [hcost.2,ha]) (le_add_of_nonneg_left (abs_nonneg _))
  constructor
  · linarith only [hc.1,he,he',hq,hsp]
  linarith only [hc.2,he,he',ha,hcost.1,hcost.2,hsp]

#print axioms TestFloor.turn_price

omit ih h4 hn hg hl h6 h hr hi hC h0 ho [Fintype V] in
/-- For a turn that changes the positive pair, the sum of the
retained coefficients is nonpositive. -/
theorem PairCharges.changed_mark {k : Fin 3} (hk : 0 < P.a v k)
    (hne : Y (P.d v 0) ≠ Y (P.d v k.succ)) :
    C v (fun _ => false) + 2 * C v Y ≤ 0 := by
  have hz : Parity g (fun _ => false) := fun _ => by simp
  rw [P.read _ _ hz,P.read _ _ hy,mul_sum,← sum_add_distrib]
  obtain ⟨m,hm⟩ := hm v
  have hkm : k = m := by_contra fun hn => not_lt.mpr (hm k hn) hk
  refine sum_nonpos fun j _ => ?_
  by_cases he : Y (P.d v 0) = Y (P.d v j.succ)
  · have hj : j ≠ m := fun hh => hne ((hh.trans hkm.symm) ▸ he)
    simp only [diff,he,if_true]
    linarith only [hm j hj]
  simp only [diff,if_true,if_neg he]
  linarith

/-- With no other changed positive pair, only the cost outside
this star can weaken the lower bound on the turn coefficient. -/
theorem TestFloor.turn_remainder (hv : v ≠ u)
    (hd : d ∈ star g v) (hd' : Y d = true) (hb : b ∈ star g v) (hb' : Y b = false)
    (hbad : ∀ t, t ≠ v → ∀ j : Fin 3, 0 < P.a t j → Y (P.d t 0) = Y (P.d t j.succ))
    {L : ℝ}
    (hL : L = 0 ∨ ∃ t, t ≠ v ∧ ∃ d q b, d ∈ star g t ∧ q ∈ star g t ∧ b ∈ star g t ∧
      d ≠ q ∧ Y d = true ∧ Y q = true ∧ Y b = false ∧
      (d ∉ star g v → L ≤ w d) ∧ (q ∉ star g v → L ≤ w q)) :
    3 * δ + 2 * max (w d) L + 8 * L ≤ C v (fun _ => false) + 2 * C v Y +
      10 * ∑ e ∈ color Y true \ star g v, w e := by
  have hc := (h.turn_price ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hv hd hd' hb hb' hL).1
  have hzero : (∑ t : Rest v, ∑ j : Fin 3, if Y (P.d t.val 0) = Y (P.d t.val j.succ)
      then 0 else max 0 (P.a t.val j)) = 0 := by
    refine sum_eq_zero fun t _ => sum_eq_zero fun j _ => ?_
    split
    · rfl
    next hne => exact max_eq_left (le_of_not_gt (fun h => hne (hbad _ t.property _ h)))
  simpa only [hzero,mul_zero,add_zero] using hc

/-- If all other changed edges are free and every other positive
pair keeps its agreement, the turn itself must have a high price. -/
theorem TestFloor.free_turn (hv : v ≠ u)
    (hd : d ∈ star g v) (hd' : Y d = true) (hb : b ∈ star g v) (hb' : Y b = false)
    (hf : ∀ e ∉ star g v, Y e = true → w e = 0)
    (hbad : ∀ t, t ≠ v → ∀ j : Fin 3, 0 < P.a t j → Y (P.d t 0) = Y (P.d t j.succ)) :
    3 * δ + 2 * w d ≤ C v (fun _ => false) + 2 * C v Y := by
  have hc := h.turn_remainder ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hv hd hd' hb hb' hbad
    (L := 0) (.inl rfl)
  have hsum : (∑ e ∈ color Y true \ star g v, w e) = 0 :=
    sum_eq_zero fun e he => hf _ (mem_sdiff.mp he).2 (mem_filter.mp (mem_sdiff.mp he).1).2
  simpa only [hsum,max_eq_left (h.nonneg d),mul_zero,add_zero] using hc

omit ih h4 hn hg hl h6 h hr hi hC h0 hm hy ho [Fintype V] in
theorem PairCharges.turn_edges {k : Fin 3} (hk : 0 < P.a v k)
    (hne : Y (P.d v 0) ≠ Y (P.d v k.succ)) :
    v ≠ u ∧ ∃ d ∈ star g v, Y d = true ∧ ∃ b ∈ star g v, Y b = false := by
  have hv : v ≠ u := by
    intro h
    rw [h,P.root] at hk
    exact lt_irrefl _ hk
  have hmem (i) : P.d v i ∈ star g v := (P.star_eq v) ▸ mem_image_of_mem _ (mem_univ i)
  refine ⟨hv,?_⟩
  cases h1 : Y (P.d v 0) <;> cases h2 : Y (P.d v k.succ)
  · exact (hne (h1.trans h2.symm)).elim
  · exact ⟨_,hmem _,h2,_,hmem _,h1⟩
  · exact ⟨_,hmem _,h1,_,hmem _,h2⟩
  exact (hne (h1.trans h2.symm)).elim

/-- Even if both arms at one vertex have positive prices, a change
that is free elsewhere cannot cross just one positive pair there. -/
theorem TestFloor.second_mark (hδ : 0 < δ)
    {k : Fin 3} (hk : 0 < P.a v k) (hne : Y (P.d v 0) ≠ Y (P.d v k.succ))
    (hf : ∀ e ∉ star g v, Y e = true → w e = 0) :
    ∃ t, t ≠ v ∧ ∃ j : Fin 3, 0 < P.a t j ∧ Y (P.d t 0) ≠ Y (P.d t j.succ) := by
  obtain ⟨hv,d,hd,hd',b,hb,hb'⟩ := P.turn_edges hk hne
  by_contra! hbad
  have hc := h.free_turn ih h4 hn hg hl h6 hr hi hC h0 P hm hy ho hv hd hd' hb hb' hf hbad
  linarith only [hc,P.changed_mark hm hy hk hne,hδ,h.nonneg d]

#print axioms TestFloor.second_mark

end
end RailBridge.Paired
