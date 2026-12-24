import ManyPairs.LiftEven
import CycleMidpoint.DenseSet

/-!
# An exchange cycle through an unmarked vertex

Split each marked pair. A circuit in the split graph gives the required cycle.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V} {A : Finset E} {t : V}
    {v : J → V} {M : J → Finset E}

private theorem circuit_through {W F : Type} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {h : F → W × W} {D : Finset F} {e : F}
    (he : e ∈ D) (hd : EvenState h D) :
    ∃ C ⊆ D, e ∈ C ∧ CycleMidpoint.Circuit h C := by
  let S := D.powerset.filter fun C => e ∈ C ∧ EvenState h C
  obtain ⟨C,hC,hmin⟩ := exists_min_image S card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),he,hd⟩⟩
  obtain ⟨hCD,heC,hCeven⟩ := mem_filter.mp hC
  refine ⟨C,mem_powerset.mp hCD,heC,⟨⟨e,heC⟩,hCeven,?_⟩⟩
  intro B hBC hBne hBeven
  by_cases heB : e ∈ B
  · exact eq_of_subset_of_card_le hBC (hmin B (mem_filter.mpr
      ⟨mem_powerset.mpr (hBC.trans (mem_powerset.mp hCD)),heB,hBeven⟩))
  · have hrest : EvenState h (C \ B) := CycleMidpoint.rest_even hCeven hBeven hBC
    have heRest : e ∈ C \ B := mem_sdiff.mpr ⟨heC,heB⟩
    have hle := hmin (C \ B) (mem_filter.mpr
      ⟨mem_powerset.mpr ((sdiff_subset.trans (mem_powerset.mp hCD))),heRest,hrest⟩)
    have hlt : (C \ B).card < C.card := by
      rw [card_sdiff hBC]
      exact Nat.sub_lt (card_pos.mpr ⟨e,heC⟩) (card_pos.mpr hBne)
    omega

theorem exchange_cycle
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : EvenState g A)
    (ht : (A ∩ star g t).Nonempty)
    (hv : Function.Injective v)
    (hn : ∀ j, v j ≠ t)
    (hm : ∀ j, M j ⊆ A ∩ star g (v j) ∧ (M j).card = 2) :
    ∃ C ⊆ A, EvenState g C ∧ (C ∩ star g t).card = 2 ∧
      ∀ j, Even (C ∩ M j).card := by
  let H := manySplit g v M
  obtain ⟨e,he⟩ := ht
  obtain ⟨heA,het⟩ := mem_inter.mp he
  have hm' : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2 :=
    fun j => ⟨(hm j).1.trans inter_subset_right,(hm j).2⟩
  obtain ⟨Y,hYeven,hYphysical,hYconnector⟩ := manySplit_lift hl hm' hv ha
  have heY : Sum.inl e ∈ Y := (hYphysical e).mpr heA
  obtain ⟨D,hD,heD,hCircuit⟩ := circuit_through heY hYeven
  let C := univ.filter fun e => Sum.inl e ∈ D
  have hCeven : EvenState g C := manySplit_project_edges D v M hCircuit.even
  have hCA : C ⊆ A := by
    intro e heC
    have hi : Sum.inl e ∈ D := (mem_filter.mp heC).2
    exact (hYphysical e).mp (hD hi)
  have hDphysical : D = C.image Sum.inl := by
    ext z
    rcases z with e|j
    · simp [C]
    · constructor
      · intro hj
        have hodd := (hYconnector j).mp (hD hj)
        have hAM : A ∩ M j = M j :=
          inter_eq_right.mpr ((hm j).1.trans inter_subset_left)
        rw [hAM,(hm j).2] at hodd
        exact ((by decide : ¬Odd 2) hodd).elim
      · simp
  have htVertex : Sum.inl t ∈ CycleMidpoint.vertices H D := by
    have hEnd := CycleMidpoint.ends_mem (g := H) heD
    have hestar : Sum.inl e ∈ star H (.inl t) := by
      change Sum.inl e ∈ star (manySplit g v M) (.inl t)
      rw [manySplit_full_star hl v M t hn]
      exact mem_image_of_mem Sum.inl het
    rw [CycleMidpoint.star_iff (manySplit_loopless hl v M)] at hestar
    rcases hestar with hestar|hestar
    · exact hestar ▸ hEnd.1
    · exact hestar ▸ hEnd.2
  have htDegree := hCircuit.degree (manySplit_loopless hl v M) htVertex
  rw [manySplit_full_star hl v M t hn,hDphysical] at htDegree
  have htEq : C.image (Sum.inl : E → E ⊕ J) ∩
      (star g t).image (Sum.inl : E → E ⊕ J) =
      (C ∩ star g t).image (Sum.inl : E → E ⊕ J) := by
    ext z
    rcases z with e|j <;> simp
  rw [htEq,card_image_of_injective _ Sum.inl_injective] at htDegree
  refine ⟨C,hCA,hCeven,htDegree,?_⟩
  intro j
  have hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j) := by
    intro i j hij hvij
    exact (hij (hv hvij)).elim
  have hp := manySplit_project_pair D hl v M
    (fun j => (hm j).1.trans inter_subset_right) hd hCircuit.even j
  rw [hDphysical] at hp
  have hproj : (univ.filter fun e =>
      Sum.inl e ∈ C.image (Sum.inl : E → E ⊕ J)) = C := by ext; simp
  rw [hproj] at hp
  have hconnector : Sum.inr j ∉ C.image (Sum.inl : E → E ⊕ J) := by simp
  exact Nat.not_odd_iff_even.mp (fun hodd => hconnector (hp.mpr hodd))

#print axioms exchange_cycle

end
end RailBridge.Paired
