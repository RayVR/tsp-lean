import TwoShoreRank
import LevelPrices

/-!
# Repairs on minimal cuts

Each nonempty cut contains a bond. Add a cheapest edge of each
monochrome bond. This connects both colors with the same repair.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a : E → V × V} {w : E → ℝ}

private def cutSets (a : E → V × V) : Set (Finset E) :=
  {Q | Q.Nonempty ∧ ∃ U : Finset V, Q = border a U}

/-- All inclusion-minimal nonempty cuts. Count each edge set once. -/
def bonds (a : E → V × V) : Finset (Finset E) :=
  (Set.toFinite {Q | Minimal (· ∈ cutSets a) Q}).toFinset

omit [Fintype V] [DecidableEq E] in
private theorem bond_cut (Q : ↥(bonds a)) : Q.val ∈ cutSets a := by
  have hm : Minimal (· ∈ cutSets a) Q.val := by
    simpa only [bonds,Set.Finite.mem_toFinset,Set.mem_setOf_eq] using Q.property
  exact hm.1

omit [Fintype V] [DecidableEq E] in
private theorem cheap (w : E → ℝ) (Q : ↥(bonds a)) :
    ∃ e ∈ Q.val, ∀ d ∈ Q.val, w e ≤ w d :=
  exists_min_image Q.val w (bond_cut Q).1

private def cheapest (w : E → ℝ) (Q : ↥(bonds a)) := (cheap w Q).choose

/-- Six times the bound on the mean repair cost. -/
def bondCost (a : E → V × V) (w : E → ℝ) : ℝ :=
  ∑ Q : ↥(bonds a), (min Q.val.card 6 : ℕ) * w (cheapest w Q)

omit [DecidableEq E] in
private theorem hit_bonds (ha : Connected a univ) {X : Finset E}
    (h : ∀ Q : ↥(bonds a), ∃ e ∈ Q.val, e ∈ X) : Connected a X := by
  intro f hf u v
  by_contra hn
  let U := univ.filter fun d => f d = true
  have hb (e : E) : e ∈ border a U ↔ f (a e).1 ≠ f (a e).2 := by
    cases h₁ : f (a e).1 <;> cases h₂ : f (a e).2 <;> simp [border,U,h₁,h₂]
  have hu : (border a U).Nonempty := by
    by_contra he
    apply hn
    apply ha f _ u v
    intro e _
    exact by_contra fun hne => he ⟨e,(hb e).mpr hne⟩
  obtain ⟨Q,hQ,hm⟩ := (cutSets a).toFinite.exists_minimal_le
    (a := border a U) ⟨hu,U,rfl⟩
  have hmem : Q ∈ bonds a := (Set.Finite.mem_toFinset _).mpr hm
  obtain ⟨d,hd,hx⟩ := h ⟨Q,hmem⟩
  exact (hb d).mp (hQ hd) (hf d hx)

private def patches (a : E → V × V) (w : E → ℝ) (y : E → Bool) : Finset E :=
  (univ.filter fun Q : ↥(bonds a) => ∃ b, ∀ e ∈ Q.val, y e = b).image (cheapest w)

private theorem patches_connect (ha : Connected a univ) (y : E → Bool) (b : Bool) :
    Connected a (color y b ∪ patches a w y) := by
  apply hit_bonds ha
  intro Q
  by_cases h : ∃ d ∈ Q.val, y d = b
  · obtain ⟨d,hd,hb⟩ := h
    exact ⟨d,hd,mem_union_left _ (by simp [color,hb])⟩
  push_neg at h
  refine ⟨cheapest w Q,(cheap w Q).choose_spec.1,mem_union_right _ (mem_image_of_mem _ ?_)⟩
  exact mem_filter.mpr ⟨mem_univ _,!b,fun d hd => Bool.eq_not_iff.mpr (h d hd)⟩
variable [Fintype I] {p : I → ℝ} {x : I → E → Bool}

private theorem patches_cost (hw : ∀ e, 0 ≤ w e) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : ∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty →
      monoMass p x (border a U) ≤ (border a U).card / (6:ℝ)) :
    6 * (∑ i, p i * ∑ e ∈ patches a w (x i), w e) ≤ bondCost a w := by
  have first (i) : p i * (∑ e ∈ patches a w (x i), w e) ≤
      ∑ Q : ↥(bonds a), (if ∃ b, ∀ e ∈ Q.val, x i e = b then p i else 0) * w (cheapest w Q) := by
    have hb : (∑ e ∈ patches a w (x i), w e) ≤
        ∑ Q ∈ univ.filter (fun Q : ↥(bonds a) => ∃ b, ∀ e ∈ Q.val, x i e = b), w (cheapest w Q) :=
      sum_image_le_of_nonneg (fun d _ => hw d)
    refine (mul_le_mul_of_nonneg_left hb (hp i)).trans_eq ?_
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro Q _
    split <;> simp
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => first i)) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro Q _
  rw [← sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hw _)
  obtain ⟨hn,U,he⟩ := bond_cut Q
  have hu : U.Nonempty ∧ Uᶜ.Nonempty := by
    obtain ⟨d,hd⟩ := he ▸ hn
    have h := (mem_filter.mp hd).2
    by_cases hh : (a d).1 ∈ U
    · exact ⟨⟨_,hh⟩,⟨_,mem_compl.mpr (fun h' => h (iff_of_true hh h'))⟩⟩
    have hv := Classical.byContradiction (fun h' => h (iff_of_false hh h'))
    exact ⟨⟨_,hv⟩,⟨_,mem_compl.mpr hh⟩⟩
  change 6 * monoMass p x Q.val ≤ _
  rw [he,Nat.cast_min,Nat.cast_ofNat]
  have hq := hm U hu.1 hu.2
  have hone : monoMass p x (border a U) ≤ 1 := monoMass.le hp ht
  exact le_min (by linarith) (by linarith)
/-- Only the bonds that contain no free edge can cost anything. -/
def positiveBonds (a : E → V × V) (w : E → ℝ) : Set (Finset E) :=
  {Q | Q ∈ bonds a ∧ ∀ e ∈ Q, 0 < w e}

omit [Fintype V] in
theorem bondCost_le (hw : ∀ e, 0 ≤ w e) (hd : (positiveBonds a w).PairwiseDisjoint id) :
    bondCost a w ≤ ∑ e, w e := by
  classical
  let P := univ.filter fun Q : ↥(bonds a) => ∀ e ∈ Q.val, 0 < w e
  have hp : (P : Set ↥(bonds a)).PairwiseDisjoint (fun Q => Q.val) := by
    intro Q hQ R hR hn
    exact @hd Q.val ⟨Q.property,(mem_filter.mp hQ).2⟩
      R.val ⟨R.property,(mem_filter.mp hR).2⟩ (fun h => hn (Subtype.ext h))
  refine le_trans (b := ∑ e ∈ P.biUnion (fun Q => Q.val), w e) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => hw d))
  rw [sum_biUnion hp]
  unfold P
  rw [sum_filter]
  refine sum_le_sum fun Q _ => ?_
  obtain ⟨he,hmin⟩ := (cheap w Q).choose_spec
  split
  · calc
      _ ≤ (Q.val.card : ℝ) * w (cheapest w Q) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (hw _)
      _ = ∑ _ ∈ Q.val, w (cheapest w Q) := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hmin
  next h =>
    push_neg at h
    obtain ⟨e,he,h⟩ := h
    have hz : w (cheapest w Q) = 0 := le_antisymm ((hmin _ he).trans h) (hw _)
    rw [hz,mul_zero]
/-- The same distribution works for all prices that satisfy the bond bound. -/
theorem bond_repairs {g : E → Option V × Option V} (hg : Quartic g) (o : V)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : ∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty →
      monoMass p x (border (interior g o) U) ≤ (border (interior g o) U).card / (6:ℝ))
    (hw : ∀ d, 0 ≤ w d) :
    ∃ H : I → Finset E, (∀ i v b, Connected (interior g v) (color (x i) b ∪ H i)) ∧
      6 * (∑ i, p i * ∑ d ∈ H i, w d) ≤ bondCost (interior g o) w :=
  ⟨fun i => patches (interior g o) w (x i),fun i v b => interior_change _ o v
    (patches_connect (interior_connected hg o) (x i) b),patches_cost hw hp ht hm⟩

variable {g : E → Option V × Option V} {C : Option V → (E → Bool) → ℝ}

/-- Both root price inequalities hold when the bond cost fits the total edge price. -/
theorem bond_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hl : ∀ d, (g d).1 ≠ (g d).2) (hc : SixCuts g)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, StarPrice (star g v) (C v)) (h0 : C none = fun _ => 0)
    (o : V) (hcost : bondCost (interior g o) w ≤ ∑ d, w d) : PriceReply g none w C := by
  obtain ⟨r,hi,he⟩ := number_star _ (hg.degree none)
  have hr : Ports g r := ⟨hi,he⟩
  have paid (A B D : V → E)
      (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ D v ∈ star g (some v) ∧
        A v ≠ B v ∧ A v ≠ D v ∧ B v ≠ D v) :
      RootTests (PaidLaw g A B D r w) := by
    apply root_tests_of_omit
    intro s
    obtain ⟨J,hJ,q,y,hq,ht,hy,hm,hu,hs,_,_,htwo⟩ :=
      two_part_response hg hl (hc.simple hg h4) hc
        (fun v => ⟨(h v).1,(h v).2.1,(h v).2.2.2.1⟩) hr s
    obtain ⟨H,hH,hpaid⟩ := bond_repairs hg o hq ht (htwo o) hw
    exact ⟨J,hJ,q,y,H,hq,ht,hy,hH,hpaid.trans hcost,fun v => (hm v).ge,
      fun v => hu v _ (h v).1 _ (h v).2.2.1,hs⟩
  obtain ⟨P,hP,hout⟩ := prices_of_paid hg hr (fun v => hC (some v)) paid
  refine ⟨P,hP,fun y hy => ?_⟩
  obtain ⟨z,H,hz,hz',hH,hu⟩ := hout y hy
  exact ⟨z,H,hz,hz',fun b => away_of_interior (hH o b),by simpa [Fintype.sum_option,h0] using hu⟩

#print axioms bondCost_le
#print axioms bond_repairs
#print axioms bond_reply

end
end RailBridge.Paired
