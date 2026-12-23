import RootTrace
import LevelPrices
import PartitionCharge

/-!
# A common price bound for all root states

Give each extension of the specified root colors the same weight.
The mean vertex term is the sum of the means on the individual stars.
The trace estimate bounds the mean repair cost by half the minimum
cost of a spanning tree after root deletion. More connections reduce this bound.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ} {S : Finset E}
    {C : Option V → (E → Bool) → ℝ}

/-- Sum of the four state prices at each nonroot vertex. -/
def StarPriceSum (g : E → Option V × Option V) (C : Option V → (E → Bool) → ℝ) (t : ℝ) : Prop :=
  ∃ (p : V → Fin 4 → E) (z : V → Fin 4 → ℝ),
    (∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g (some v) ∧
      ∀ x, C (some v) x = z v (cutState (x ∘ p v))) ∧ t = ∑ v, ∑ j, z v j

theorem star_price_sum_exists (hC : ∀ v, StarPrice (star g v) (C v)) :
    ∃ t, StarPriceSum g C t := by
  choose p hp he z _ hz using fun v => hC (some v)
  exact ⟨_,p,z,fun v => ⟨hp v,he v,hz v⟩,rfl⟩

theorem StarPriceSum.sum {t : ℝ} (ht : StarPriceSum g C t)
    (hg : Quartic g) (hc : SixCuts g) (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (h0 : C none = fun _ => 0) (y : E → Bool) :
    4 * (∑ x : RootColors g y, ∑ v, C v x.val) = Fintype.card (RootColors g y) * t := by
  obtain ⟨p,z,hp,rfl⟩ := ht
  simp_rw [Fintype.sum_option,h0,zero_add]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [(hp v).2.2]
  exact uniform_site hg hc hs y (hp v).1 (hp v).2.1 (z v)

omit [Fintype V] [DecidableEq V] in
theorem two_fees {o : V} (ha : Connected (interior g o) univ)
    (hw : ∀ d, 0 ≤ w d) (x : E → Bool) :
    ∃ H, (∀ b, Away g none (color x b ∪ H)) ∧
      ∑ d ∈ H, w d ≤ fee (interior g o) w (color x false) +
        fee (interior g o) w (color x true) := by
  obtain ⟨A,hA,h₁⟩ := fee_attained (X := color x false) (w := w) ha
  obtain ⟨B,hB,h₂⟩ := fee_attained (X := color x true) (w := w) ha
  refine ⟨A ∪ B,fun b => away_of_interior (r := o) ?_,?_⟩
  · cases b
    · exact connected_mono hA (union_subset_union (Subset.refl _) subset_union_left)
    exact connected_mono hB (union_subset_union (Subset.refl _) subset_union_right)
  rw [h₁,h₂]
  exact (le_add_of_nonneg_right (sum_nonneg fun d _ => hw d)).trans_eq sum_union_inter

/-- Each choice of root bits gives the same upper bound. -/
theorem slice_response (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (hw : ∀ d, 0 ≤ w d) (h0 : C none = fun _ => 0)
    (o : V) (hS : ∀ d ∈ S, w d = 0)
    {k b : ℕ} (hk : b < k) {F : Fin k → Finset E}
    (hf : ∀ j, Connected (interior g o) (S ∪ F j))
    (hcount : ∀ e, (univ.filter fun j => e ∈ F j).card ≤ b)
    {t : ℝ} (ht : StarPriceSum g C t)
    {y : E → Bool} (hy : Even (∑ d ∈ star g none, (y d).toNat)) :
    ∃ x H, Parity g x ∧ (∀ d ∈ star g none, x d = y d) ∧
      (∀ b, Away g none (color x b ∪ H)) ∧
      6 * (∑ d ∈ H, w d) + ∑ v, C v x ≤ 6 * ((b : ℝ)/k) * fee (interior g o) w ∅ + t / 4 := by
  letI := RootColors.nonempty_of_even o hg hy
  let h (x : RootColors g y) (b) := fee (interior g o) w (color x.val b)
  let D (x : RootColors g y) := 6 * (h x false + h x true) + ∑ v, C v x.val
  obtain ⟨x,_,hx⟩ := exists_min_image univ D univ_nonempty
  have hmin := sum_le_sum (fun i hi => hx i hi)
  simp only [D,h,sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hmin
  have ha := root_trace_fee h4 hg hc o y hw hk hf hcount hS
  rw [sum_add_distrib] at ha
  have hz := ht.sum hg hc (hc.simple hg h4) h0 y
  obtain ⟨H,hH,hb⟩ := two_fees (interior_connected hg o) hw x.val
  refine ⟨_,H,x.property.1,x.property.2,hH,?_⟩
  have hn : 0 < (Fintype.card (RootColors g y) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : D x ≤ 6 * ((b : ℝ)/k) * fee (interior g o) w ∅ + t / 4 := by
    apply le_of_mul_le_mul_left _ hn
    unfold D h
    linarith only [hmin,ha,hz]
  unfold D h at hd
  linarith only [hb,hd]

/-- Two disjoint connections always suffice for the estimate with coefficient three. -/
theorem common_fee_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (hw : ∀ d, 0 ≤ w d) (h0 : C none = fun _ => 0)
    (o : V) {t : ℝ} (ht : StarPriceSum g C t)
    (hle : 3 * fee (interior g o) w ∅ + t / 4 ≤ ∑ d, w d) : PriceReply g none w C := by
  obtain ⟨F,hf,hc'⟩ := interior_trees hg o
  refine ⟨_,StarPrice.zero (hg.degree _),fun y hy => ?_⟩
  obtain ⟨x,H,hp,hx,hH,hb⟩ := slice_response h4 hg hc hw h0 o (by simp)
    (by decide : 1 < 2) hf hc' ht hy
  refine ⟨x,H,hp,hx,hH,?_⟩
  rw [add_zero]
  norm_num only at hb
  exact hb.trans hle

/-- If the density is √6 or more, zero state prices permit all edge prices. -/
theorem zero_states_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (hw : ∀ d, 0 ≤ w d) (o : V) (hS : ∀ d ∈ S, w d = 0)
    {k b : ℕ} (hk : b < k) (hd : 6 * b^2 ≤ k^2)
    (hs : ∀ f : V → V, (∀ e ∈ S, f (interior g o e).1 = f (interior g o e).2) →
      k * ((univ.image f).card - 1) ≤
        b * (univ.filter fun e => f (interior g o e).1 ≠ f (interior g o e).2).card) :
    PriceReply g none w (fun _ _ => 0) := by
  letI : Nonempty V := ⟨o⟩
  have ht : StarPriceSum g (fun _ _ => 0) 0 := by
    choose p hi he using fun v => number_star _ (hg.degree (some v))
    exact ⟨p,fun _ _ => 0,fun v => ⟨hi v,he v,fun _ => rfl⟩,by simp⟩
  have ha := interior_connected hg o
  obtain ⟨F,hf,hb⟩ := shared_connections ha (Nat.zero_lt_of_lt hk) hs
  have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hle : 6 * ((b:ℝ)/k) * fee (interior g o) w ∅ ≤ ∑ e, w e := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    have hh := mul_le_mul_of_nonneg_left (shared_minimum ha hw hS hf hb)
      (show 0 ≤ (6:ℝ) * b by positivity)
    have hq := mul_le_mul_of_nonneg_right (show 6 * (b:ℝ)^2 ≤ (k:ℝ)^2 by exact_mod_cast hd)
      (sum_nonneg (s := univ) fun e _ => hw e)
    refine le_trans ?_ hq
    apply le_trans _ (hh.trans_eq (by ring : _ = 6 * (b:ℝ)^2 * ∑ e, w e))
    exact le_of_eq (by field_simp; ring)
  refine ⟨_,StarPrice.zero (hg.degree _),fun y hy => ?_⟩
  obtain ⟨x,H,hx,hy',hH,hpay⟩ := slice_response h4 hg hc hw rfl o hS hk hf
    (fun e => by rw [card_filter]; exact hb e) ht hy
  refine ⟨x,H,hx,hy',hH,?_⟩
  simpa using (hpay.trans (by simpa using hle : _ ≤ ∑ d, w d))

#print axioms slice_response
#print axioms common_fee_reply
#print axioms zero_states_reply

end
end RailBridge.Paired

/-!
# A count from free edges on an atom

After root deletion the edges cover all vertices with one possible exception.
After contraction of that set, three disjoint connections exist.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ} {S : Finset E}
    {C : Option V → (E → Bool) → ℝ}

/-- With at most one exception, each vertex has a neighbor along a free edge. -/
theorem dense_of_cover (hg : Quartic g) (hc : SixCuts g) (o s : V)
    (hp : ∀ v, v ≠ s → ∃ e ∈ S, e ∈ star (interior g o) v) :
    TripleDensity (interior g o) S := by
  intro f hf
  by_cases hn : (univ.image f).card ≤ 1
  · omega
  let F := Option.map f
  let D (j : Option V) := univ.filter fun v => F v = j
  let charge (v : Option V) : ℕ := if v = none ∨ v = some s then 2 else 0
  have ht : ∑ v, charge v = 4 := by simp [Fintype.sum_option,charge]
  have hset : univ.image F = insert none ((univ.image f).image some) := by
    ext j
    cases j <;> simp [F,Option.map_eq_some_iff]
    exact ⟨fun ⟨_,i,_,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨_,_,rfl,h⟩⟩
  have hcard : (univ.image F).card = (univ.image f).card + 1 := by
    rw [hset,card_insert_of_not_mem (by simp),card_image_of_injective _ (Option.some_injective V)]
  have htwo (v : V) (hv : v ≠ s) : 2 ≤ (D (some (f v))).card := by
    obtain ⟨d,hd,ht⟩ := hp _ hv
    let a := (interior g o d).1
    let b := (interior g o d).2
    have he : f a = f b := hf d hd
    have hh : (a = v ∧ b ≠ v) ∨ (a ≠ v ∧ b = v) := by
      have hh : ¬(a = v ↔ b = v) := by simpa [star,a,b] using ht
      tauto
    apply one_lt_card.mpr
    rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨some v,by simp [D,F],some b,by simp [D,F,← he,ha],by simp [Ne.symm hb]⟩
    exact ⟨some v,by simp [D,F],some a,by simp [D,F,he,hb],by simp [Ne.symm ha]⟩
  have hq := partition_edges g F 6 charge (by
    intro j hj hnot
    change 6 ≤ _ + ∑ v ∈ D j, charge v
    rw [show univ.filter (fun e => decide (F (g e).1 = j) ≠ decide (F (g e).2 = j)) =
      border g (D j) by ext; simp [border,D]]
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨u,hu⟩ := hnot
    have hi : i ∈ D (F i) := by simp [D]
    have hu' : u ∉ D (F i) := by simp [D,hu]
    by_cases hsmall : i = none ∨ i = some s
    · have hp : 2 ≤ ∑ v ∈ D (F i), charge v :=
        (show 2 = charge i from (if_pos hsmall).symm).trans_le
          (single_le_sum (f := charge) (fun _ _ => Nat.zero_le _) hi)
      rw [card_border_eq_boundary]
      have := hg.cuts (fun v => decide (v ∈ D (F i))) ⟨i,u,by simp [hi,hu']⟩
      omega
    rcases i with _|v
    · exact (hsmall (.inl rfl)).elim
    have hs : v ≠ s := by simpa using hsmall
    obtain ⟨b,hb,hne⟩ := exists_ne_of_one_lt_card (s := univ.image f) (by omega) (f v)
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    rw [card_border_eq_boundary]
    exact le_add_right (hc _ (htwo v hs) (one_lt_card.mpr
      ⟨none,by simp [D,F],some w,by simp [D,F,hne],by simp⟩))) (by omega)
  let P := univ.filter fun d => f (interior g o d).1 ≠ f (interior g o d).2
  have hb : univ.filter (fun d => F (g d).1 ≠ F (g d).2) ⊆ P ∪ star g none := by
    intro d
    rcases h : g d with ⟨_|a,_|b⟩ <;> simp [P,F,h,interior,star]
  have hu := (card_le_card hb).trans (card_union_le _ _)
  rw [hg.degree] at hu
  rw [ht,hcard] at hq
  change 3 * ((univ.image f).card - 1) ≤ P.card
  omega

/-- No restriction on the number of parts or on the intersections of cuts. -/
theorem free_stars_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (hw : ∀ d, 0 ≤ w d)
    (o s : V) (hS : ∀ d ∈ S, w d = 0)
    (hp : ∀ v, v ≠ s → ∃ e ∈ S, e ∈ star (interior g o) v) :
    PriceReply g none w (fun _ _ => 0) :=
  zero_states_reply h4 hg hc hw o hS (b := 1) (k := 3) (by decide) (by decide)
    (fun f hf => by simpa only [one_mul] using dense_of_cover hg hc o s hp f hf)

omit [Fintype V] [DecidableEq V] in
/-- Assign price zero to the contracted edges.
Their total initial price bounds the cost of their use in any repair. -/
theorem contract_fee {a : E → V × V} (ha : Connected a univ)
    (hw : ∀ d, 0 ≤ w d) (S : Finset E) :
    ∃ q : E → ℝ, (∀ d, 0 ≤ q d) ∧ (∀ d ∈ S, q d = 0) ∧ fee a q ∅ ≤ fee a w S ∧
      ∀ H : Finset E, (∑ d ∈ H, w d) ≤ (∑ d ∈ H, q d) + ∑ d ∈ S, w d := by
  let q (e) : ℝ := if e ∈ S then 0 else w e
  have hq (e) : 0 ≤ q e := by unfold q; split <;> simp [hw e]
  have hz (d) (h : d ∈ S) : q d = 0 := if_pos h
  refine ⟨q,hq,hz,?_,fun H => ?_⟩
  · obtain ⟨F,hF,he⟩ := fee_attained (X := S) (w := w) ha
    rw [he]
    apply (fee_le (w := q) ha (show Connected a (∅ ∪ (S ∪ F)) by simpa)).trans
    have hu := sum_union_inter (f := q) (s₁ := S) (s₂ := F)
    rw [sum_eq_zero hz,zero_add] at hu
    apply le_trans ((le_add_of_nonneg_right (sum_nonneg fun d _ => hq d)).trans_eq hu)
    exact sum_le_sum fun d _ => by unfold q; split <;> simp [hw d]
  · have hu := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := H) (s₂ := S))
      (f := w) (fun d _ _ => hw d)
    apply le_trans _ (add_le_add le_rfl hu)
    rw [show H ∩ S = H.filter fun e => e ∈ S by ext; simp, sum_filter,← sum_add_distrib]
    exact sum_le_sum fun d _ => by unfold q; split <;> simp

/-- A set of edges can also have positive cost. Add its full price
after the calculation on the contracted graph. -/
theorem contracted_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hc : SixCuts g) (hw : ∀ d, 0 ≤ w d) (h0 : C none = fun _ => 0)
    (o : V) {k b : ℕ} (hk : b < k)
    (hs : ∀ f : V → V, (∀ e ∈ S, f (interior g o e).1 = f (interior g o e).2) →
      k * ((univ.image f).card - 1) ≤
        b * (univ.filter fun e => f (interior g o e).1 ≠ f (interior g o e).2).card)
    {t : ℝ} (ht : StarPriceSum g C t)
    (hle : 6 * (∑ d ∈ S, w d) + 6 * ((b : ℝ)/k) * fee (interior g o) w S + t / 4 ≤ ∑ d, w d) :
    PriceReply g none w C := by
  letI : Nonempty V := ⟨o⟩
  obtain ⟨F,hf,hb⟩ := shared_connections (interior_connected hg o) (Nat.zero_lt_of_lt hk) hs
  obtain ⟨q,hq,hz,hm,hcost⟩ := contract_fee (interior_connected hg o) hw S
  refine ⟨_,StarPrice.zero (hg.degree _),fun y hy => ?_⟩
  obtain ⟨x,H,hp,hx,hH,hpay⟩ := slice_response h4 hg hc hq h0 o hz hk hf
    (fun e => by rw [card_filter]; exact hb e) ht hy
  have hu := hcost H
  refine ⟨x,H,hp,hx,hH,?_⟩
  rw [add_zero]
  linarith only [hle,hpay,hu,mul_le_mul_of_nonneg_left hm
    (show (0 : ℝ) ≤ 6 * (b/k) by positivity)]

#print axioms free_stars_reply
#print axioms contracted_reply

end
end RailBridge.Paired
