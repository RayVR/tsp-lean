import MatchingCuts.Join

/-!
# A common boundary choice

Of the 252 balanced directions on a chosen cut, at most two
give a constant color. Each side can exclude two further choices
to keep the inner links available.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

omit [Fintype E] [DecidableEq E] in
theorem inside_out (hz : ∀ e, z (g e).1 ≠ z (g e).2) (C : Finset V) (e : E) : shade g z Cᶜ e ≠ shade g z C e := by
  by_cases h : (g e).1 ∈ C
  · simp [shade,h,(hz e).symm]
  simp [shade,h,hz e]

theorem Mixed.reverse (h : Mixed g z C T) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hc : Major g C) : Mixed g z Cᶜ (border g C \ T) := by
  refine ⟨by rw [border_complement]; exact sdiff_subset,by rw [card_sdiff h.1,hc.2.2,h.2.1],?_⟩
  intro b he
  apply h.2.2 b
  ext e
  by_cases hb : e ∈ border g C
  · have hh := Finset.ext_iff.mp he e
    simp only [ports,border_complement,mem_filter,mem_sdiff,hb,true_and] at hh ⊢
    have hn := inside_out hz C e
    exact ⟨fun ht => same_bool hn.symm (fun h' => (hh.mpr h'.symm) ht),
      fun hb' => Classical.byContradiction fun ht => hn ((hh.mp ht).trans hb'.symm)⟩
  exact iff_of_false (fun he => hb (h.1 he)) fun he' => hb (mem_filter.mp he').1

private theorem half_exclusions (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C) :
    ∃ H : Finset (Finset E), H.card ≤ 2 ∧ ∀ A, Half g C A → traceOn g C A ∈ H := by
  by_cases h : ∃ A, Half g C A
  · obtain ⟨A,ha⟩ := h
    refine ⟨{traceOn g C A,border g C \ traceOn g C A},?_,fun B hb => ?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    simpa using ha.unique hb hl hw hm hc
  exact ⟨∅,by simp,fun A ha => (h ⟨A,ha⟩).elim⟩

theorem joint_choices (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C) :
    ∃ L : Finset (Finset E), 246 ≤ L.card ∧
      ∀ T ∈ L, Protected g z C T ∧ Protected g z Cᶜ (border g C \ T) := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨H,hH,ha⟩ := half_exclusions hl hw hm hc
  obtain ⟨J,hJ,hb⟩ := half_exclusions hl hw hm hc.other
  let U := border g C
  let B := (univ.image (ports g z C)) ∪ H ∪ J.image (fun S => U \ S)
  have hs : B.card ≤ 6 := by
    have hf : (univ.image (ports g z C)).card ≤ 2 := card_image_le.trans (by simp)
    have hj : (J.image (fun S => U \ S)).card ≤ 2 := card_image_le.trans hJ
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hf hH)) hj)
  refine ⟨U.powersetCard 5 \ B,?_,fun T ht => ?_⟩
  · have h₁ : (U.powersetCard 5).card = 252 := by rw [card_powersetCard,hc.2.2]; decide
    have h₂ := card_sdiff_add_card_inter (U.powersetCard 5) B
    have h₃ : (U.powersetCard 5 ∩ B).card ≤ B.card := card_le_card inter_subset_right
    omega
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  obtain ⟨ht,hc'⟩ := mem_powersetCard.mp ht
  have hmix : Mixed g z C T := by
    refine ⟨ht,hc',fun b he => hn (mem_union_left _ (mem_union_left _ ?_))⟩
    exact mem_image.mpr ⟨b,mem_univ _,he.symm⟩
  refine ⟨⟨hmix,fun A ha' he => hn (mem_union_left _ (mem_union_right _ (he.symm ▸ ha A ha')))⟩,
    hmix.reverse hz hc,fun A hb' he => hn (mem_union_right _ ?_)⟩
  exact mem_image.mpr ⟨_,hb A hb',by rw [← he]; exact relative_twice ht⟩

#print axioms joint_choices

private theorem across {f : E → Bool} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C)
    (ha : Covers g C f) (hb : Covers g Cᶜ f) (hx : Major g X) (b : Bool) :
    ∃ e ∈ border g X, f e = b := by
  have sub (Y : Finset V) (hy : Major g Y) (hs : Y ⊆ C ∨ Y ⊆ Cᶜ) :
      ∃ e ∈ border g Y, f e = b := by
    rcases hs with hs|hs
    · obtain ⟨e,h,c,_⟩ := ha Y hs hy b
      exact ⟨e,h,c⟩
    obtain ⟨e,h,c,_⟩ := hb Y hs hy b
    exact ⟨e,h,c⟩
  by_cases h : X ⊆ C ∨ X ⊆ Cᶜ
  · exact sub _ hx h
  by_cases h' : Xᶜ ⊆ C ∨ Xᶜ ⊆ Cᶜ
  · simpa only [border_complement] using sub _ hx.other h'
  have hi : ¬ Disjoint C X := fun hd => h (.inr fun _ hv => mem_compl.mpr
    (fun hv' => disjoint_left.mp hd hv' hv))
  have hn : ¬ C ⊆ X := fun hs => h' (.inr (other_subset hs))
  have ho : 5 ≤ (C ∪ X)ᶜ.card := by
    obtain ⟨v,hv,hv'⟩ := not_subset.mp (fun hh => h' (.inl hh))
    rw [compl_union]
    exact corner_size hl hw hm hc.other hx.other ⟨v,mem_inter.mpr ⟨mem_compl.mpr hv',hv⟩⟩
  obtain ⟨h₁,_,h₂,_⟩ := crossing hl hw hm hc hx hi hn (fun hh => h (.inl hh)) ho
  have ht : (traceOn g C (C ∩ X)).card = 5 := by
    have he : C \ (C ∩ X) = C \ X := by ext; simp
    have hh := border_difference g (show C ∩ X ⊆ C from inter_subset_left)
    rw [he,h₂.2.2,hc.2.2,h₁.2.2,inter_comm (border g C)] at hh
    unfold traceOn
    omega
  obtain ⟨e,he,hb,hc⟩ := ha _ inter_subset_left h₁ b
  exact ⟨e,(mem_union.mp (border_meet g C X he)).resolve_left (hc ht),hb⟩

theorem prescribed_factors (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C)
    (ht : Protected g z C T) (ht' : Protected g z Cᶜ (border g C \ T)) :
    ∃ f : E → Bool, Responds g z C T f ∧ (∀ v b, (color f b ∩ star g v).card = 2) ∧
      ∀ X, Major g X → ∀ b, ∃ e ∈ border g X, f e = b := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨a,ha,da,ca⟩ := solve_matching hg hz hw hm hc T ht
  obtain ⟨b,hb,db,cb⟩ := solve_matching hg hz hw hm hc.other _ ht'
  let f (e) := if e ∈ contacts g C then a e else b e
  have hf (e) (h : e ∈ contacts g C) : f e = a e := if_pos h
  have hf' (e) (h : e ∈ contacts g Cᶜ) : f e = b e := by
    by_cases h₁ : e ∈ contacts g C
    · obtain ⟨he,he',hn⟩ := distinct_classes hz disjoint_compl_right h₁ h
      rw [hf e h₁]
      by_cases heT : e ∈ T
      · rw [(ha e he).mpr heT]
        exact same_bool hn (fun hh => (mem_sdiff.mp ((hb e he').mp hh)).2 heT)
      rw [(hb e he').mpr (mem_sdiff.mpr ⟨he,heT⟩)]
      exact same_bool (fun hh => heT ((ha e he).mp hh)) hn.symm
    exact if_neg h₁
  refine ⟨f,fun e he => by rw [hf e (touching he),ha e he],fun v => ?_,
    fun _ hx b => across hl hw hm hc (ca.congr hf) (cb.congr hf') hx b⟩
  by_cases h : v ∈ C
  · exact da.same h hf
  exact db.same (mem_compl.mpr h) hf'

#print axioms prescribed_factors

end
end RailBridge.Paired.Ten
