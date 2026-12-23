import ManyPairs.ThirdContact

/-!
# Two distinct tree links at each selected vertex
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r v : V} {F U A : Finset V} {D : Finset E}

variable {K L : Finset (SearchGroup V E)}

/-- The first vertex has a group of links into the rest. -/
private theorem first_incident (hv : v ∈ U) (h : SearchGroups g v (U.erase v) K)
    (hn : 1 ≤ (star g v ∩ inside g U).card) :
    ∃ c ∈ K, c.link ∈ star g v ∧ c.edges.card ≤ (star g v ∩ inside g U).card := by
  obtain ⟨e,he,hi⟩ := show ∃ e ∈ star g v, e ∈ inside g U from by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star g v ∩ inside g U).card from hn)
    exact ⟨e,(mem_inter.mp he).1,(mem_inter.mp he).2⟩
  have hex : ∃ x ∈ U.erase v, True := by
    obtain ⟨ha,hb⟩ := mem_inside.mp hi
    by_cases ht : (g e).1 = v
    · have ht' : (g e).2 ≠ v := by simpa [star,ht] using he
      exact ⟨_,mem_erase.mpr ⟨ht',hb⟩,trivial⟩
    exact ⟨_,mem_erase.mpr ⟨ht,ha⟩,trivial⟩
  obtain ⟨x,hx,_⟩ := hex
  have hh : ∃ c ∈ K, c.edges ⊆ star g v := by
    by_contra! hj
    have hf := h.connect (fun a => decide (a = v)) (by
      intro c hc
      obtain ⟨a,ha,hv'⟩ := not_subset.mp (hj c hc)
      exact ⟨a,ha,by simpa [star] using hv'⟩) x hx
    simp [(mem_erase.mp hx).1] at hf
  obtain ⟨c,hc,hcv⟩ := hh
  have hsu := h.sub hc
  rw [insert_erase hv] at hsu
  exact ⟨c,hc,hcv (h.incident c hc).1,card_le_card (subset_inter hcv hsu)⟩

private theorem on_search_side (hr : r ∉ U) (hA : A ⊆ U)
    (hcut : ∀ e ∈ inside g U, (g e).1 ∈ A ↔ (g e).2 ∈ A)
    (hd : ∀ x ∈ U, x ∈ F → 2 ≤ (star g x ∩ inside g (insert r U)).card) :
    ∀ x ∈ A, x ∈ F → 2 ≤ (star g x ∩ inside g (insert r A)).card := by
  intro x hx hx'
  refine (hd x (hA hx) hx').trans (card_le_card fun e he => ?_)
  obtain ⟨hs,hi⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨hs,mem_inside.mpr ?_⟩
  have hm : (g e).1 ∈ A ∨ (g e).2 ∈ A := by
    by_cases h : (g e).1 = x
    · exact Or.inl (h.symm ▸ hx)
    have h₂ : (g e).2 = x := by simpa [star,h] using hs
    exact Or.inr (h₂.symm ▸ hx)
  obtain ⟨hi,hj⟩ := mem_inside.mp hi
  simp only [mem_insert] at hi hj ⊢
  by_cases hb : (g e).1 = r
  · have hn : (g e).1 ∉ A := fun h => hr (hb ▸ hA h)
    tauto
  by_cases hc : (g e).2 = r
  · have hn : (g e).2 ∉ A := fun h => hr (hc ▸ hA h)
    tauto
  have ht := hcut e (mem_inside.mpr ⟨hi.resolve_left hb,hj.resolve_left hc⟩)
  tauto

/-- The two links differ, and one of them has no alternative in its group. -/
private theorem star_search_aux (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : SeparateNeighbors g F)
    (hr : r ∉ U) (hj : Joins g univ (insert r U))
    (hd : ∀ x ∈ U, x ∈ F → 2 ≤ (star g x ∩ inside g (insert r U)).card) :
    ∃ L, SearchGroups g r U L ∧ ∀ x ∈ U, x ∈ F →
      ∃ c ∈ L, ∃ d ∈ L, c ≠ d ∧ c.link ∈ star g x ∧ d.link ∈ star g x ∧ c.edges.card = 1 := by
  induction U using Finset.strongInductionOn generalizing r with
  | _ U ih =>
    rcases eq_empty_or_nonempty U with rfl | hU
    · obtain ⟨L,h⟩ := search_groups hl hr hj
      exact ⟨L,h,by simp⟩
    by_cases h : Joins g univ U
    · have hx : U ⊂ insert r U :=
        ⟨subset_insert _ _, fun hi => hr (hi (mem_insert_self _ _))⟩
      obtain ⟨d, _, hac⟩ := not_disjoint_iff.mp (joins_iff_cut.mp hj U hU hx)
      have hdD : d ∈ inside g (insert r U) \ inside g U := by
        refine mem_sdiff.mpr ⟨(mem_inter.mp hac).1, ?_⟩
        intro hi
        exact (mem_border.mp (mem_inter.mp hac).2)
          ⟨fun _ => (mem_inside.mp hi).2, fun _ => (mem_inside.mp hi).1⟩
      let D := inside g (insert r U) \ inside g U
      obtain ⟨e,heD,v,hv,hve,hvF,hd'⟩ := third_neighbor_link hl hs hr hd
        (show D = inside g (insert r U) \ inside g U from rfl) ⟨d,hdD⟩
      obtain ⟨K,hK,hp⟩ := ih (U.erase v) (erase_ssubset hv) (not_mem_erase v U)
        (by rwa [insert_erase hv]) (by rwa [insert_erase hv])
      let b : SearchGroup V E := ⟨r,e,D⟩
      refine ⟨insert b K,add_search_first hl hr hv hve hK,?_⟩
      intro x hxu hxF
      by_cases hxv : x = v
      · subst x
        obtain ⟨hn,hc⟩ := hvF hxF
        obtain ⟨c,hcK,hcv,hcm⟩ := first_incident hv hK hn
        have hbK : b ∉ K := by
          intro hh
          have he' : e ∈ inside g U := by
            rw [←insert_erase hv]
            exact hK.sub hh heD
          exact (mem_sdiff.mp heD).2 he'
        have hb : b.link ∈ star g v := by
          have hne : v ≠ r := fun eq => hr (eq ▸ hv)
          change e ∈ star g v
          rcases hve with hv'|hv' <;> simp [star,hv',hne,hne.symm]
        have hbc : b ≠ c := fun eq => hbK (eq.symm ▸ hcK)
        rcases hc with hb'|hc'
        · exact ⟨b,mem_insert_self _ _,c,mem_insert_of_mem hcK,hbc,hb,hcv,hb'⟩
        have hp' := card_pos.mpr (show c.edges.Nonempty from ⟨_,(hK.incident _ hcK).1⟩)
        exact ⟨c,mem_insert_of_mem hcK,b,mem_insert_self _ _,hbc.symm,hcv,hb,by omega⟩
      obtain ⟨a,ha,b,hb,hh⟩ := hp x (mem_erase.mpr ⟨hxv,hxu⟩) hxF
      exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,hh⟩
    · rw [joins_iff_cut] at h
      push_neg at h
      obtain ⟨A, hA, hAU, ha⟩ := h
      let B := U \ A
      have hu : A ∪ B = U := union_sdiff_of_subset hAU.subset
      have hb : B ⊂ U := by
        refine ⟨sdiff_subset, fun hh => ?_⟩
        obtain ⟨x, hx⟩ := hA
        exact (mem_sdiff.mp (hh (hAU.subset hx))).2 hx
      have he (e) (he : e ∈ inside g U) : (g e).1 ∈ A ↔ (g e).2 ∈ A := by
        exact Classical.byContradiction fun hen =>
          disjoint_left.mp ha (mem_univ e) (mem_inter.mpr ⟨he, mem_border.mpr hen⟩)
      have he' (e) (heU : e ∈ inside g U) : (g e).1 ∈ B ↔ (g e).2 ∈ B := by
        simp only [B, mem_sdiff, (mem_inside.mp heU).1, (mem_inside.mp heU).2, he e heU]
      obtain ⟨J,hJ,hpJ⟩ := ih A hAU (fun h => hr (hAU.subset h))
        (to_side hAU.subset he hj) (on_search_side hr hAU.subset he hd)
      obtain ⟨K,hK,hpK⟩ := ih B hb (fun h => hr (hb.subset h))
        (to_side hb.subset he' hj) (on_search_side hr hb.subset he' hd)
      have hdis : Disjoint A B :=
        disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
      obtain ⟨ht,hd'⟩ := side_edges hl (by rwa [hu]) hdis r
      refine ⟨J ∪ K,hu ▸ add_search_side hdis ht hd' hJ hK,?_⟩
      intro x hx hf
      rw [← hu,mem_union] at hx
      rcases hx with hx|hx
      · obtain ⟨a,ha,c,hc,hh⟩ := hpJ x hx hf
        exact ⟨a,mem_union_left _ ha,c,mem_union_left _ hc,hh⟩
      obtain ⟨a,ha,c,hc,hh⟩ := hpK x hx hf
      exact ⟨a,mem_union_right _ ha,c,mem_union_right _ hc,hh⟩

variable [Fintype V] [Nontrivial V]

theorem star_search (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (hs : SeparateNeighbors g F) (hF : ∀ v ∈ F, (star g v).card = 4) :
    ∃ (r : V) (L : Finset (SearchGroup V E)), SearchGroups g r (univ.erase r) L ∧
      ∀ x ∈ F, ∃ c ∈ L, ∃ d ∈ L,
        c ≠ d ∧ c.link ∈ star g x ∧ d.link ∈ star g x ∧ c.edges.card = 1 := by
  have hex : ∃ r : V, r ∉ F := by
    by_contra! h
    let r : V := Classical.arbitrary V
    have hu := hs r
    have hs' : star g r ⊆ (star g r).filter fun e => ∃ x ∈ F, x ≠ r ∧ e ∈ star g x := by
      intro e he
      refine mem_filter.mpr ⟨he,?_⟩
      by_cases ha : (g e).1 = r
      · have hn : (g e).2 ≠ r := by simpa [star,ha] using he
        exact ⟨_,h _,hn,by simp [star,hl e]⟩
      exact ⟨_,h _,ha,by simp [star,Ne.symm (hl e)]⟩
    have := (card_le_card hs').trans hu
    rw [hF r (h r)] at this
    omega
  obtain ⟨r,hr⟩ := hex
  have hj : Joins g univ (insert r (univ.erase r)) := by
    rw [insert_erase (mem_univ _)]
    intro v _ u _ f hf
    by_contra hn
    have hb := hc f ⟨v,u,hn⟩
    have hz : boundary g f = 0 :=
      sum_eq_zero fun e _ => by simp [jump,hf e (by simp)]
    omega
  obtain ⟨L,hL,h⟩ := star_search_aux hl hs (not_mem_erase _ _) hj (by
    intro x _ hx
    rw [insert_erase (mem_univ _),show inside g univ = univ by ext; simp,inter_univ,hF x hx]
    decide)
  exact ⟨r,L,hL,fun x hx => h x (mem_erase.mpr ⟨fun h => hr (h ▸ hx),mem_univ _⟩) hx⟩

#print axioms star_search

end
end RailBridge.Paired
