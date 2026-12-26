import KleinWalks

/-!
# A flow for two cycles of visits

The cut bound rules out a single path between the cycles.
Two distinct paths can absorb the sum of all remaining values.
This proof has no length bound on the cycles.
-/

namespace RailBridge.CapWord
open Finset Binary Subdivision.LineCore

variable {E I J : Type} [Fintype E] [DecidableEq E] {R : Equiv.Perm (E × Bool)}
    {U : Word I (E × Bool)} {W : Word J (E × Bool)}

def crossingPaths (S : Finset (E × Bool)) : Finset E :=
  univ.filter fun e => ¬ ((e,false) ∈ S ↔ (e,true) ∈ S)

theorem sum_crossing (S : Finset (E × Bool)) (z : E → Tint) :
    ∑ p ∈ S, z p.1 = ∑ e ∈ crossingPaths S, z e := by
  have he : univ.filter (fun p => p ∈ S) = S := by ext; simp
  conv_lhs => rw [← he,sum_filter,Fintype.sum_prod_type]
  rw [crossingPaths,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  by_cases h : (e,false) ∈ S <;> by_cases h' : (e,true) ∈ S <;> simp [h,h',Klein.twice]

/-- No union of cycles has only one path to its complement. -/
theorem no_bridge (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card)
    (S : Finset (E × Bool)) (hs : ∀ p, p ∈ S ↔ R p ∈ S) :
    (crossingPaths S).card ≠ 1 := by
  intro hc
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have hh (a) : ¬ ((a,false) ∈ S ↔ (a,true) ∈ S) ↔ a = e := by
    simpa [crossingPaths] using
      (show a ∈ crossingPaths S ↔ a ∈ ({e} : Finset E) by rw [he])
  let f (a : E) := decide ((a,false) ∈ S)
  have hm (p : E × Bool) (hp : p ≠ (e,true)) : f p.1 = decide (p ∈ S) := by
    obtain ⟨a,b⟩ := p
    cases b
    · rfl
    have ha : a ≠ e := fun ha => hp (by rw [ha])
    exact decide_eq_decide.mpr (not_not.mp (mt (hh a).mp ha))
  have hn : PathSubtour.Nonconstant f := by
    refine ⟨e,(R (e,true)).1,?_⟩
    have h : R (e,true) ≠ (e,true) := fun h => hR _ (congrArg Prod.fst h.symm)
    rw [hm _ h]
    exact fun hf => (hh e).mpr rfl ((decide_eq_decide.mp hf).trans (hs (e,true)).symm)
  have hb : (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1) ⊆
      {(e,true), R.symm (e,true)} := by
    intro p hp
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    have hr : R p ≠ (e,true) := fun he => h.2 (R.eq_symm_apply.mpr he)
    apply (mem_filter.mp hp).2
    rw [hm _ h.1,hm _ hr]
    exact decide_eq_decide.mpr (hs p)
  have hu := (h4 f hn).trans ((card_le_card hb).trans (card_insert_le _ _))
  rw [card_singleton] at hu
  omega

omit [Fintype E] in
private theorem zero_total (S : Finset E) (hs : S.card ≠ 1) :
    ∃ z : E → Tint, (∀ e, z e ≠ 0) ∧ ∑ e ∈ S, z e = 0 := by
  by_cases h : S = ∅
  · exact ⟨fun _ => Klein.color 0,fun _ => Klein.color_ne _,by simp [h]⟩
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let T := (S.erase a).erase b
  obtain ⟨u,v,hu,hv,he⟩ := (show ∀ w : Tint, ∃ u v : Tint, u ≠ 0 ∧ v ≠ 0 ∧
    u + (v + w) = 0 by decide) (∑ _ ∈ T, Klein.color 0)
  let z := fun e => if e = a then u else if e = b then v else Klein.color 0
  refine ⟨z,fun e => by unfold z; split_ifs <;> first | assumption | exact Klein.color_ne _,?_⟩
  have ht : (∑ e ∈ T, z e) = ∑ _ ∈ T, Klein.color 0 := by
    refine sum_congr rfl ?_
    intro e he'
    simp only [T,mem_erase] at he'
    simp [z,he'.1,he'.2.1]
  rw [← add_sum_erase S z ha,← add_sum_erase _ z (mem_erase.mpr ⟨hab.symm,hb⟩),ht]
  simpa [z,hab.symm] using he

omit [Fintype E] in
private theorem stable_word {S : Finset (E × Bool)}
    (hs : ∀ p, p ∈ S ↔ R p ∈ S)
    (hu : ∀ i, U.pos (U.next i) = R (U.pos i)) (i j) :
    U.pos i ∈ S ↔ U.pos j ∈ S := by
  have h := U.cyclic (fun i => if U.pos i ∈ S then 1 else 0)
    (fun k => by simp only [hu,← hs (U.pos k)]) i j
  by_cases hi : U.pos i ∈ S <;> by_cases hj : U.pos j ∈ S <;> simp [hi,hj] at h ⊢

/-- Two cycles of visits suffice for a flow, including loops in the
graph whose vertices are the cycles. -/
theorem Pair.flow [Fintype I] [Nonempty I] [Nonempty J] (h : Pair R U W)
    (ht : ∀ p, p ∉ trianglePorts R) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card) :
    KleinFlow R := by
  let S := univ.image U.pos
  have hu (i) : U.pos i ∈ S := mem_image_of_mem _ (mem_univ _)
  have hw (j) : W.pos j ∉ S := by
    intro he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    have hh : (Sum.inl i : I ⊕ J) = Sum.inr j := h.inj hi
    contradiction
  have hs (p) : p ∈ S ↔ R p ∈ S := by
    obtain ⟨i|j,rfl⟩ := (h.range p).mpr (ht p)
    · change U.pos i ∈ S ↔ R (U.pos i) ∈ S
      rw [← h.left]
      exact iff_of_true (hu _) (hu _)
    change W.pos j ∈ S ↔ R (W.pos j) ∈ S
    rw [← h.right]
    exact iff_of_false (hw _) (hw _)
  obtain ⟨z,hz,hz'⟩ := zero_total _ (no_bridge hR h4 S hs)
  refine ⟨z,hz,?_⟩
  intro T hT
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  have he (p) : p ∈ T ↔ if p ∈ S then U.pos i ∈ T else W.pos j ∈ T := by
    obtain ⟨k|k,rfl⟩ := (h.range p).mpr (ht p)
    · simp only [port,Sum.elim_inl,hu,if_true]
      exact stable_word hT h.left k i
    simp only [port,Sum.elim_inr,hw,if_false]
    exact stable_word hT h.right k j
  rw [sum_crossing]
  by_cases hi : U.pos i ∈ T ↔ W.pos j ∈ T
  · have hem : crossingPaths T = ∅ := by
      ext a
      simp [crossingPaths,he (a,false),he (a,true),hi]
    simp [hem]
  have heq : crossingPaths T = crossingPaths S := by
    ext a
    simp only [crossingPaths,mem_filter,he (a,false),he (a,true)]
    split_ifs <;> tauto
  rw [heq,hz']

#print axioms Pair.flow

end RailBridge.CapWord
