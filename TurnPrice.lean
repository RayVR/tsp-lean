import TurnBoundary
import LevelTrade

/-!
# A price at each turn

Order the possible turns. At each turn use the first price level
that permits a common boundary with this last vertex. The total
of these prices gives the change in the minimum repair price.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {w : E → ℝ}

omit [DecidableEq E] in
/-- When fewer paid edges permit more positions, each position has a first
price level. Use zero if no level can permit that position. -/
theorem position_price [DecidableEq V] (hw : ∀ e, 0 ≤ w e)
    {A : Finset E → Finset V} (ha : Antitone A) (v : V) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
      (l < b ↔ v ∈ A ∅ \ A P) := by
  classical
  by_cases hv : v ∈ A ∅
  · let L := insert 0 (univ.image w)
    let K := L.filter fun t => v ∈ A (univ.filter fun e => t < w e)
    have h₀ : (0 : ℝ) ∈ L := mem_insert_self ..
    obtain ⟨t,ht,hm⟩ := exists_max_image L id ⟨0,h₀⟩
    have ht' : (univ.filter fun e => t < w e) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨e,he⟩
      exact (not_lt_of_ge (hm (w e)
        (mem_insert_of_mem (mem_image_of_mem w (mem_univ e))))) (mem_filter.mp he).2
    have htK : t ∈ K := mem_filter.mpr ⟨ht,by rw [ht']; exact hv⟩
    obtain ⟨b,hb,hmin⟩ := exists_min_image K id ⟨t,htK⟩
    obtain ⟨hbL,hba⟩ := mem_filter.mp hb
    refine ⟨b,?_,fun l hl P hp => ?_⟩
    · rcases mem_insert.mp hbL with h|h
      · exact h.ge
      obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact hw e
    rw [mem_sdiff,and_iff_right hv,← not_le,not_iff_not]
    constructor
    · intro h
      apply ha _ hba
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt h ((hp e).mp he)⟩
    intro h
    obtain ⟨c,hc,hm'⟩ := exists_max_image (L.filter fun c => c ≤ l) id
      ⟨0,mem_filter.mpr ⟨h₀,hl⟩⟩
    obtain ⟨hcL,hcl⟩ := mem_filter.mp hc
    refine le_trans (hmin c (mem_filter.mpr ⟨hcL,ha ?_ h⟩)) hcl
    intro e he
    apply (hp e).mpr
    exact lt_of_not_ge fun hle => (not_lt_of_ge (hm' (w e) (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_image_of_mem w (mem_univ e)),hle⟩))) (mem_filter.mp he).2
  exact ⟨0,le_rfl,fun _ hl P _ => by simp [hv,not_lt_of_ge hl]⟩

variable [Fintype V]

omit [DecidableEq E] in
private theorem shift_price_le (hw : ∀ e, 0 ≤ w e) (f : E → ℝ)
    {a b : V → ℝ} (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (h : ∀ l : ℝ, 0 ≤ l →
      (∑ e ∈ univ.filter (fun e => l < w e), f e) =
      ((univ.filter fun v => l < b v).card : ℝ) - (univ.filter fun v => l < a v).card) :
    (∑ e, w e * f e) ≤ (∑ v, b v) - ∑ v, a v := by
  classical
  let p : E ⊕ V ⊕ V → ℝ := Sum.elim w (Sum.elim a b)
  let g : E ⊕ V ⊕ V → ℝ := Sum.elim f (Sum.elim (fun _ => 1) (fun _ => -1))
  have hp : ∀ i, 0 ≤ p i := by
    rintro (e|v|v)
    · exact hw e
    · exact ha v
    exact hb v
  have hg (l : ℝ) (hl : 0 ≤ l) : (∑ i ∈ univ.filter (fun i => l < p i), g i) ≤ 0 := by
    rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [g,p,Sum.elim_inl,Sum.elim_inr,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      mul_neg,h l hl]
    linarith
  have := (level_sums hp g hg).1
  simp only [Fintype.sum_sum_type,p,g,Sum.elim_inl,Sum.elim_inr,mul_neg,mul_one,sum_neg_distrib]
    at this
  linarith

omit [DecidableEq E] in
theorem shift_price (hw : ∀ e, 0 ≤ w e) (f : E → ℝ)
    {a b : V → ℝ} (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (h : ∀ l : ℝ, 0 ≤ l →
      (∑ e ∈ univ.filter (fun e => l < w e), f e) =
      ((univ.filter fun v => l < b v).card : ℝ) - (univ.filter fun v => l < a v).card) :
    (∑ e, w e * f e) = (∑ v, b v) - ∑ v, a v := by
  apply le_antisymm (shift_price_le hw f ha hb h)
  have hh := shift_price_le hw (fun e => -f e) hb ha (fun l hl => by
    rw [sum_neg_distrib,h l hl,neg_sub])
  rw [show (∑ e, w e * -f e) = -(∑ e, w e * f e) by simp [sum_neg_distrib]] at hh
  linarith


variable [DecidableEq V] [Nonempty V] {G : E → V × V}

/-- At every level the prices above the level count the positions
that have no common boundary yet. Vertices that can never be last
get price zero. Each order gives the same change in total price. -/
theorem turn_prices (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e) (T : Finset V)
    {r : V → ℕ} (hr : Function.Injective r) :
    ∃ a : (E → Bool) → V → ℝ, (∀ x v, 0 ≤ a x v) ∧
      (∀ x v l, 0 ≤ l → (a x v ≤ l ↔ v ∈ T → (∃ u ∈ T, r u < r v) →
        ∃ z : V → ZMod 2, z v ≠ 0 ∧ (∀ u, z u ≠ 0 → u ∈ T ∧ r u ≤ r v) ∧
        ∀ b, ∃ d : E → ZMod 2, (∀ e, l < w e → x e ≠ b → d e = 0) ∧
          ∀ f, (∑ e, d e * Binary.diff G f e) = ∑ u, z u * f u)) ∧
      (T = univ → ∀ x l, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
        (univ.filter fun v => l < a x v).card = ∑ b, repairRank G (color x b) P) ∧
      ∀ x y (σ : V → Bool), (∀ v ∉ T, ∀ e ∈ star G v, y e = (x e != σ v)) →
        ∀ f : E → ℝ, (∀ l : ℝ, 0 ≤ l → ∀ P : Finset E, (∀ e, e ∈ P ↔ l < w e) →
          (∑ e ∈ P, f e) = (∑ b, (repairRank G (color y b) P : ℝ)) -
            ∑ b, (repairRank G (color x b) P : ℝ)) →
        (∑ e, w e * f e) = (∑ v, a y v) - ∑ v, a x v := by
  obtain ⟨A,hm,ha,hu,he⟩ := turn_counts hall T hr
  choose a h₀ hcut using fun x v => position_price hw (ha x) v
  have hh (x l) (hl : 0 ≤ l) (P : Finset E) (hp : ∀ e, e ∈ P ↔ l < w e) :
      (univ.filter fun v => l < a x v).card + (A x P).card = (A x ∅).card := by
    rw [show (univ.filter fun v => l < a x v) = A x ∅ \ A x P by
      ext v
      simp only [mem_filter,mem_univ,true_and,hcut x v l hl P hp]]
    exact card_sdiff_add_card_eq_card (ha x (empty_subset P))
  have hzero (x : E → Bool) (b) : repairRank G (color x b) ∅ = 0 := by
    rw [repairRank_eq_zero_iff hall,compl_empty,union_eq_right.mpr (subset_univ _)]
    exact hall
  have hfree (x v) : v ∈ A x ∅ ↔ v ∈ T ∧ ∃ u ∈ T, r u < r v := by
    rw [hm]
    constructor
    · rintro ⟨z,hz,hz',hh'⟩
      refine ⟨(hz' v hz).1,?_⟩
      apply Classical.byContradiction
      intro hmin
      obtain ⟨R,_,hR⟩ := hh' false
      have hsum : ∑ u, z u = z v := by
        refine sum_eq_single_of_mem v (mem_univ v) fun u _ hne => ?_
        exact by_contra fun hn => hmin ⟨u,(hz' u hn).1,lt_of_le_of_ne (hz' u hn).2 (hr.ne hne)⟩
      have := hR (fun _ => 1)
      simp [Binary.diff,hsum,Ne.symm hz] at this
    rintro ⟨hv,u,hu,hlt⟩
    let z : V → ZMod 2 := Pi.single u 1 + Pi.single v 1
    have hne : v ≠ u := fun h => hlt.ne (congrArg r h.symm)
    refine ⟨z,by simp [z,Pi.single_apply,hne],fun w h => ?_,?_⟩
    · by_cases hwu : w = u
      · exact hwu.symm ▸ And.intro hu hlt.le
      by_cases hwv : w = v
      · subst w; exact ⟨hv,le_rfl⟩
      simp [z,Pi.single_apply,hwu,hwv] at h
    apply (joint_boundary_iff (x := x) (P := ∅) z).mp
    intro b f hf
    have hcon := hall (fun i => decide (f i = f v))
      (fun e _ => by simp [hf e (.inl (by simp))]) u v
    have heq : f u = f v := by simpa using hcon
    simp only [z,Pi.add_apply,add_mul,sum_add_distrib]
    simp [Pi.single_apply,ite_mul,heq,CharTwo.add_self_eq_zero]
  refine ⟨a,h₀,fun x v l hl => ?_,fun hT x l hl P hp => ?_,fun x y σ hs f hf => ?_⟩
  · rw [← not_lt,hcut x v l hl (univ.filter fun e => l < w e) (by simp),
      mem_sdiff,hfree,hm]
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h hv he => by_contra fun hn => h ⟨⟨hv,he⟩,hn⟩,
      fun h hh => hh.2 (h hh.1.1 hh.1.2)⟩
  · have h := hu hT x ∅
    simp only [hzero,sum_const_zero,zero_add] at h
    have := hu hT x P
    have := hh x l hl P hp
    omega
  apply shift_price hw f (h₀ x) (h₀ y)
  intro l hl
  let P := univ.filter fun e => l < w e
  have hp (e) : e ∈ P ↔ l < w e := by simp [P]
  have ht := he x y σ hs ∅
  simp only [hzero,sum_const_zero,zero_add] at ht
  have heq := he x y σ hs P
  have hx := hh x l hl P hp
  have hy := hh y l hl P hp
  rw [hf l hl P hp,← Nat.cast_sum,← Nat.cast_sum,sub_eq_sub_iff_add_eq_add]
  exact_mod_cast (by omega :
    (∑ b, repairRank G (color y b) P) + (univ.filter fun v => l < a x v).card =
    (univ.filter fun v => l < a y v).card + ∑ b, repairRank G (color x b) P)

/-- With all vertices as possible turns, the sum of the individual
prices is the full minimum repair price. It suffices to connect
the same boundary in each color at each position separately. -/
theorem ordered_repair_price (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    {r : V → ℕ} (hr : Function.Injective r) (x : E → Bool) :
    ∃ (a : V → ℝ) (H : Finset E), (∀ v, 0 ≤ a v) ∧
      (∀ v l, 0 ≤ l → (a v ≤ l ↔ (∃ u, r u < r v) →
        ∃ z : V → ZMod 2, z v ≠ 0 ∧ (∀ u, z u ≠ 0 → r u ≤ r v) ∧
        ∀ b, ∃ d : E → ZMod 2, (∀ e, l < w e → x e ≠ b → d e = 0) ∧
          ∀ f, (∑ e, d e * Binary.diff G f e) = ∑ u, z u * f u)) ∧
      (∀ b, Connected G (color x b ∪ H)) ∧
      (∑ e ∈ H, w e) = (∑ v, a v) ∧
      ∀ F, (∀ b, Connected G (color x b ∪ F)) → (∑ v, a v) ≤ ∑ e ∈ F, w e := by
  obtain ⟨a,h₀,hcut,hfull,_⟩ := turn_prices hall hw univ hr
  obtain ⟨H,hh,hmin⟩ := minimum_common_repair hall w x
  refine ⟨a x,H,h₀ x,fun v l hl => ?_,hh,?_⟩
  · simpa only [mem_univ,true_and,true_implies] using hcut x v l hl
  have heq : (∑ e ∈ H, w e) = ∑ v, a x v := by
    have ht := shift_price hw (fun e => if e ∈ H then 1 else 0)
      (a := fun _ => 0) (fun _ => le_rfl) (h₀ x) (fun l hl => by
        let P := univ.filter fun e => l < w e
        have hp (e) : e ∈ P ↔ l < w e := by simp [P]
        rw [hfull rfl x l hl P hp,minimum_repair_level hall hl hp hh hmin]
        simp [not_lt_of_ge hl,← sum_filter,filter_mem_eq_inter,P,inter_comm])
    simpa [mul_ite,← sum_filter,filter_mem_eq_inter] using ht
  exact ⟨heq,fun F hF => heq.symm.le.trans (hmin F hF)⟩

#print axioms ordered_repair_price
#print axioms turn_prices
end
end RailBridge.Paired
