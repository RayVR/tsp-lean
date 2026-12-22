import CycleMidpoint.Breaks

/-!
# One stable cycle

A stable cycle controls all but one other split cycle. This prevents a sign
matching from deleting three or more edges of one cut.
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired
open scoped BigOperators

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {H A B : Finset E} {U : Finset V}
  {P : Finset (Finset E)}

omit [Fintype V] in
private theorem constant_of_not_split (hc : Circuit g H)
    (hn : ¬(H ∩ border g U).Nonempty) {x y : V}
    (hx : x ∈ vertices g H) (hy : y ∈ vertices g H) :
    decide (x ∈ U) = decide (y ∈ U) := by
  apply hc.constant (fun w => decide (w ∈ U)) _ hx hy
  intro e he
  have heB : e ∉ border g U := fun heB => hn ⟨e, mem_inter.mpr ⟨he, heB⟩⟩
  rw [mem_border] at heB
  by_cases h₁ : (g e).1 ∈ U <;> by_cases h₂ : (g e).2 ∈ U <;> simp_all

omit [Fintype V] in
private theorem degree_zero_not_vertex (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : x ∉ vertices g H) : (H ∩ star g x).card = 0 := by
  rw [card_eq_zero]
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  exact hx ((vertex_iff hl).mpr hn)

omit [Fintype V] in
private theorem at_most_one_split
    (h : Maximum g P) (a : ↥P) (hnear : (H \ a.val).card ≤ 1)
    (hoff : ((border g U) \ H).card ≤ 2) :
    ∀ b c : ↥P, b ≠ a → c ≠ a →
      (b.val ∩ border g U).Nonempty → (c.val ∩ border g U).Nonempty → b = c := by
  intro b c hba hca hbSplit hcSplit
  by_contra hbc
  let X := b.val ∩ border g U
  let Y := c.val ∩ border g U
  have hXY : Disjoint X Y :=
    (h.separate b.prop c.prop (fun heq => hbc (Subtype.ext heq))).mono
      inter_subset_left inter_subset_left
  have hXtwo : 2 ≤ X.card := split_crossings_two (h.circuit b.prop) hbSplit
  have hYtwo : 2 ≤ Y.card := split_crossings_two (h.circuit c.prop) hcSplit
  have hUnion : 4 ≤ (X ∪ Y).card := by
    rw [card_union_of_disjoint hXY]
    omega
  have hHit : (X ∪ Y) ∩ H ⊆ H \ a.val := by
    intro e he
    have heH := (mem_inter.mp he).2
    have heXY := mem_union.mp (mem_inter.mp he).1
    refine mem_sdiff.mpr ⟨heH, ?_⟩
    intro hea
    rcases heXY with heX | heY
    · exact disjoint_left.mp (h.separate b.prop a.prop
        (fun heq => hba (Subtype.ext heq))) (mem_inter.mp heX).1 hea
    · exact disjoint_left.mp (h.separate c.prop a.prop
        (fun heq => hca (Subtype.ext heq))) (mem_inter.mp heY).1 hea
  have hHitCard : ((X ∪ Y) ∩ H).card ≤ 1 :=
    (card_le_card hHit).trans hnear
  have hOutside : 3 ≤ ((X ∪ Y) \ H).card := by
    have hd := card_sdiff_add_card_eq_card
      (inter_subset_left : (X ∪ Y) ∩ H ⊆ X ∪ Y)
    have heq : (X ∪ Y) \ ((X ∪ Y) ∩ H) = (X ∪ Y) \ H := by
      ext e
      simp
    rw [heq] at hd
    omega
  have hsub : (X ∪ Y) \ H ⊆ border g U \ H := by
    intro e he
    rcases mem_union.mp (mem_sdiff.mp he).1 with heX | heY
    · exact mem_sdiff.mpr ⟨(mem_inter.mp heX).2, (mem_sdiff.mp he).2⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp heY).2, (mem_sdiff.mp he).2⟩
  have := (card_le_card hsub).trans hoff
  omega

/-- A stable cycle permits an even circuit on its vertices with at most one new edge. -/
theorem change_of_stable_cycle
    (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (a : ↥P) (hstable : Stable (meet g P) a)
    {r : V} (hr : r ∉ vertices g a.val)
    (hH : Circuit g H) (heven : Even H.card)
    (hvertices : vertices g H ⊆ vertices g a.val)
    (hnear : (H \ a.val).card ≤ 1) : HasChange g r := by
  classical
  obtain ⟨A, B, hAB, hAne, hAU, hbal⟩ := even_circuit_signs hH hl heven
  have hroot : Disjoint H (star g r) := by
    apply disjoint_left.mpr
    intro e heH her
    have hre : r ∈ vertices g H := (vertex_iff hl).mpr
      ⟨e, mem_inter.mpr ⟨heH, her⟩⟩
    exact hr (hvertices hre)
  have hmatchingA : ∀ x, (A ∩ star g x).card ≤ 1 := by
    intro x
    by_cases hx : x ∈ vertices g H
    · have hsum : (A ∩ star g x).card + (B ∩ star g x).card = 2 := by
        calc
          _ = ((A ∪ B) ∩ star g x).card := by
            rw [union_inter_distrib_right, card_union_of_disjoint
              ((hAB.mono_left inter_subset_left).mono_right inter_subset_left)]
          _ = (H ∩ star g x).card := by rw [hAU]
          _ = 2 := hH.degree hl hx
      rw [hbal x] at hsum
      rw [hbal x]
      omega
    · have hz := degree_zero_not_vertex (g := g) (H := H) hl hx
      have hle := card_le_card
        (inter_subset_inter (show A ⊆ H by rw [← hAU]; exact subset_union_left)
          (Subset.refl (star g x)))
      omega
  have cut_ok (X Y : Finset E) (hXY : Disjoint X Y) (hXU : X ∪ Y = H)
      (hmatch : ∀ x, (X ∩ star g x).card ≤ 1)
      (U : Finset V) (hU : 2 ≤ U.card) (hUc : 2 ≤ Uᶜ.card) :
      4 + (X ∩ border g U).card ≤
        (border g U).card + (Y ∩ border g U).card := by
    by_cases hok : 4 + (X ∩ border g U).card ≤
        (border g U).card + (Y ∩ border g U).card
    · exact hok
    obtain ⟨hfour, hbudget⟩ := bad_cut_bounds hq hH.even hXY hXU
      (hSix U hU hUc) hok
    have hoff : ((border g U) \ H).card ≤ 2 := by omega
    have hOne := at_most_one_split (g := g) h a hnear hoff
    have hz : ∃ z : ↥P, ∀ b : ↥P, b ≠ a → b ≠ z →
        ¬(b.val ∩ border g U).Nonempty := by
      by_cases hs : ∃ b : ↥P, b ≠ a ∧ (b.val ∩ border g U).Nonempty
      · obtain ⟨z, hza, hzSplit⟩ := hs
        refine ⟨z, fun b hba hbz hbSplit => hbz ?_⟩
        exact hOne b z hba hza hbSplit hzSplit
      · refine ⟨a, fun b hba _ hbSplit => ?_⟩
        exact hs ⟨b, hba, hbSplit⟩
    obtain ⟨z, hz⟩ := hz
    let base : ↥P → V := fun b =>
      (g (Classical.choose (h.ne b.prop))).1
    have hbase (b : ↥P) : base b ∈ vertices g b.val := by
      exact (ends_mem (g := g) (Classical.choose_spec (h.ne b.prop))).1
    let f : ↥P → Bool := fun b => decide (base b ∈ U)
    have hf : ∀ b ∉ ({a, z} : Finset ↥P), ∀ c ∉ ({a, z} : Finset ↥P),
        meet g P b c → f b = f c := by
      intro b hb c hc hmeet
      have hb' : b ≠ a ∧ b ≠ z := by simpa using hb
      have hc' : c ≠ a ∧ c ≠ z := by simpa using hc
      have hba := hb'.1
      have hbz := hb'.2
      have hca := hc'.1
      have hcz := hc'.2
      obtain ⟨w, hw⟩ := hmeet.2
      have hbw := (mem_inter.mp hw).1
      have hcw := (mem_inter.mp hw).2
      exact (constant_of_not_split (h.circuit b.prop) (hz b hba hbz)
        (hbase b) hbw).trans
        (constant_of_not_split (h.circuit c.prop) (hz c hca hcz)
          (hbase c) hcw).symm
    have hneighbors := hstable z f hf
    have edge_contact : ∀ e ∈ X ∩ border g U,
        (z ≠ a ∧ (g e).1 ∈ vertices g a.val ∧ (g e).1 ∈ vertices g z.val) ∨
          (z ≠ a ∧ (g e).2 ∈ vertices g a.val ∧ (g e).2 ∈ vertices g z.val) := by
      intro e he
      have heX := (mem_inter.mp he).1
      have heBorder := (mem_inter.mp he).2
      have heH : e ∈ H := by rw [← hXU]; exact mem_union_left Y heX
      have hxH := (ends_mem (g := g) heH).1
      have hyH := (ends_mem (g := g) heH).2
      have hxa := hvertices hxH
      have hya := hvertices hyH
      obtain ⟨Bx, hBx, hbx, hxb⟩ := h.partner hq hl a.prop hxa
      obtain ⟨Cy, hCy, hcy, hyc⟩ := h.partner hq hl a.prop hya
      let bx : ↥P := ⟨Bx, hBx⟩
      let cy : ↥P := ⟨Cy, hCy⟩
      have hbx' : bx ≠ a := fun heq => hbx (congrArg Subtype.val heq).symm
      have hcy' : cy ≠ a := fun heq => hcy (congrArg Subtype.val heq).symm
      by_cases hbxz : bx = z
      · exact .inl ⟨fun hza => hbx' (hbxz.trans hza), hxa, hbxz ▸ hxb⟩
      by_cases hcyz : cy = z
      · exact .inr ⟨fun hza => hcy' (hcyz.trans hza), hya, hcyz ▸ hyc⟩
      exfalso
      have hfx : f bx = decide ((g e).1 ∈ U) :=
        (constant_of_not_split (h.circuit bx.prop) (hz bx hbx' hbxz)
          (hbase bx) hxb)
      have hfy : f cy = decide ((g e).2 ∈ U) :=
        (constant_of_not_split (h.circuit cy.prop) (hz cy hcy' hcyz)
          (hbase cy) hyc)
      have habx : meet g P a bx :=
        ⟨hbx'.symm, ⟨(g e).1, mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
      have haby : meet g P a cy :=
        ⟨hcy'.symm, ⟨(g e).2, mem_inter.mpr ⟨hya, hyc⟩⟩⟩
      have hsame := hneighbors bx cy habx haby hbxz hcyz
      have hediff : decide ((g e).1 ∈ U) ≠ decide ((g e).2 ∈ U) := by
        rw [mem_border] at heBorder
        by_cases h₁ : (g e).1 ∈ U <;> by_cases h₂ : (g e).2 ∈ U <;> simp_all
      exact hediff (hfx.symm.trans (hsame.trans hfy))
    by_cases hza : z = a
    · obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (X ∩ border g U).card)
      exfalso
      rcases edge_contact e he with h | h
      · exact h.1 hza
      · exact h.1 hza
    · let T := vertices g a.val ∩ vertices g z.val
      have hT : T.card ≤ 2 :=
        h.contacts_le_two hl a.prop z.prop
          (fun heq => hza (Subtype.ext heq).symm)
      have hcover : X ∩ border g U ⊆ T.biUnion fun x => X ∩ star g x := by
        intro e he
        rcases edge_contact e he with hfirst | hsecond
        · exact mem_biUnion.mpr ⟨(g e).1, mem_inter.mpr ⟨hfirst.2.1, hfirst.2.2⟩, mem_inter.mpr
            ⟨(mem_inter.mp he).1, (star_iff hl).mpr (.inl rfl)⟩⟩
        · exact mem_biUnion.mpr ⟨(g e).2, mem_inter.mpr ⟨hsecond.2.1, hsecond.2.2⟩, mem_inter.mpr
            ⟨(mem_inter.mp he).1, (star_iff hl).mpr (.inr rfl)⟩⟩
      have hUnion := card_biUnion_le_card_mul T (fun x => X ∩ star g x) 1
        (fun x _ => hmatch x)
      have := (card_le_card hcover).trans hUnion
      omega
  have hmatchingB : ∀ x, (B ∩ star g x).card ≤ 1 := by
    intro x
    rw [← hbal x]
    exact hmatchingA x
  refine ⟨A, B, hAB, hAne, ?_, hbal, fun U hU hUc => ?_⟩
  · rwa [hAU]
  · exact ⟨cut_ok A B hAB hAU hmatchingA U hU hUc,
      cut_ok B A hAB.symm (union_comm B A ▸ hAU) hmatchingB U hU hUc⟩

/-- Add one chord to the odd complementary arc. The result is an even circuit. -/
theorem odd_chord_circuit
    (hc : Circuit g C) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (e : E) (he : e ∉ C)
    (hx : (g e).1 ∈ vertices g C) (hy : (g e).2 ∈ vertices g C)
    (hodd : C.card % 2 = 1) :
    ∃ H : Finset E, Circuit g H ∧ Even H.card ∧
      vertices g H ⊆ vertices g C ∧ (H \ C).card = 1 := by
  obtain ⟨X, hXC, eX, hXeven⟩ := hc.even_arc hx hy hodd
  let Y := C \ X
  let H := Y ∪ {e}
  have hXY : Disjoint X Y := disjoint_sdiff
  have heY : Ends g Y (g e).1 (g e).2 := eX.rest hXC hc.even
  have hevenH : EvenState g H := by
    apply heY.join (edge_ends g e)
    exact disjoint_singleton_right.mpr fun heYmem => he (sdiff_subset heYmem)
  have hXne : X.Nonempty := eX.nonempty (hl e)
  have hYcard : Y.card + X.card = C.card := card_sdiff_add_card_eq_card hXC
  have hYodd : Odd Y.card := by
    apply Nat.odd_iff.mpr
    omega
  have hHcard : H.card = Y.card + 1 := by
    unfold H
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr
      (fun heYmem => he (sdiff_subset heYmem))), card_singleton]
  have hHeven : Even H.card := by
    obtain ⟨k, hk⟩ := hYodd
    exact ⟨k + 1, by rw [hHcard]; omega⟩
  have hHvertices : vertices g H ⊆ vertices g C := by
    intro w hw
    rw [vertices_union] at hw
    rcases mem_union.mp hw with hwY | hwe
    · exact vertices_mono (g := g) sdiff_subset hwY
    · have heq : w = (g e).1 ∨ w = (g e).2 := by
        simpa [vertices] using hwe
      exact heq.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
  have hHdiff : H \ C = {e} := by
    ext d
    simp [H, Y, he]
    aesop
  have hXnotH : ∀ d ∈ X, d ∉ H := by
    intro d hdX hdH
    have hdC := hXC hdX
    have hdH' : d ∈ Y ∨ d = e := by simpa [H] using hdH
    rcases hdH' with hdY | hdeq
    · exact (mem_sdiff.mp hdY).2 hdX
    · exact he (hdeq ▸ hdC)
  have hCircuit : Circuit g H := by
    refine ⟨?_, hevenH, ?_⟩
    · exact ⟨e, by simp [H]⟩
    · intro K hKH hKne hKeven
      have heK : e ∈ K := by
        by_cases heK : e ∈ K
        · exact heK
        exfalso
        have hKC : K ⊆ C := by
          intro d hd
          have hdH := hKH hd
          have hdH' : d ∈ Y ∨ d = e := by simpa [H] using hdH
          rcases hdH' with hdY | hde'
          · exact sdiff_subset hdY
          · exact (heK (hde' ▸ hd)).elim
        have hEq := hc.minimal K hKC hKne hKeven
        obtain ⟨d, hdX⟩ := hXne
        exact hXnotH d hdX (hKH (hEq.symm ▸ hXC hdX))
      have hrestEven : EvenState g (H \ K) := rest_even hevenH hKeven hKH
      by_cases hrest : (H \ K).Nonempty
      · exfalso
        have hrestC : H \ K ⊆ C := by
          intro d hd
          have hdH := (mem_sdiff.mp hd).1
          have hdK := (mem_sdiff.mp hd).2
          have hdH' : d ∈ Y ∨ d = e := by simpa [H] using hdH
          rcases hdH' with hdY | hde'
          · exact sdiff_subset hdY
          · exact (hdK (hde' ▸ heK)).elim
        have hEq := hc.minimal (H \ K) hrestC hrest hrestEven
        obtain ⟨d, hdX⟩ := hXne
        have hdC := hXC hdX
        exact hXnotH d hdX (mem_sdiff.mp (hEq.symm ▸ hdC)).1
      · have hHK : H ⊆ K := by
          intro d hdH
          by_cases hdK : d ∈ K
          · exact hdK
          · exact (hrest ⟨d, mem_sdiff.mpr ⟨hdH, hdK⟩⟩).elim
        exact Subset.antisymm hKH hHK
  exact ⟨H, hCircuit, hHeven, hHvertices, by rw [hHdiff, card_singleton]⟩

/-- A chord of a stable odd cycle gives the rooted balanced change. -/
theorem change_of_stable_odd_cycle_with_chord
    (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (a : ↥P) (hstable : Stable (meet g P) a)
    {r : V} (hr : r ∉ vertices g a.val)
    (hodd : a.val.card % 2 = 1) (e : E) (he : e ∉ a.val)
    (hx : (g e).1 ∈ vertices g a.val) (hy : (g e).2 ∈ vertices g a.val) :
    HasChange g r := by
  obtain ⟨H, hH, heven, hvertices, hnear⟩ :=
    odd_chord_circuit (h.circuit a.prop) hl e he hx hy hodd
  exact change_of_stable_cycle h hq hl hSix a hstable hr hH heven hvertices
    (by rw [hnear])

/-- A stable even cycle gives the rooted balanced change. -/
theorem change_of_stable_even_cycle
    (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (a : ↥P) (hstable : Stable (meet g P) a)
    {r : V} (hr : r ∉ vertices g a.val) (heven : Even a.val.card) :
    HasChange g r := by
  exact change_of_stable_cycle h hq hl hSix a hstable hr (h.circuit a.prop)
    heven (Subset.refl _) (by simp)

#print axioms change_of_stable_cycle
#print axioms odd_chord_circuit
#print axioms change_of_stable_odd_cycle_with_chord
#print axioms change_of_stable_even_cycle

end
end CycleMidpoint
