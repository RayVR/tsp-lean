import CycleMidpoint.Breaks

/-!
# An arc hidden behind two cycle contacts

A shore behind two packing cycles forces one neighboring cycle to meet the
shore on each arc between a pair of contacts.
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired
open scoped BigOperators

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {P : Finset (Finset E)}

/-- Select two contacts on `F` with a hidden vertex on each arc. -/
theorem hidden_arc
    (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    {C D F : Finset E} (hC : C ∈ P) (hD : D ∈ P) (hF : F ∈ P)
    (hCD : C ≠ D) (hCF : C ≠ F) (hDF : D ≠ F)
    {v : V} (hvC : v ∈ vertices g C) (hvD : v ∈ vertices g D)
    (U Z : Finset V) (hZ : Z = U \ (vertices g C ∪ vertices g D))
    (hout : border g U \ (C ∪ D) ⊆ F)
    (houtCard : (border g U \ (C ∪ D)).card = 2)
    (hcontacts : ∀ w ∈ U, (w ∈ vertices g C ∨ w ∈ vertices g D) →
      w ≠ v → w ∈ vertices g F)
    (hpairC : ((vertices g C ∩ U) ∩ vertices g F).card = 0 ∨
      ((vertices g C ∩ U) ∩ vertices g F).card = 2)
    (hpairD : ((vertices g D ∩ U) ∩ vertices g F).card = 0 ∨
      ((vertices g D ∩ U) ∩ vertices g F).card = 2)
    (hZne : Z.Nonempty) :
    ∃ T X : Finset E, ∃ x y : V,
      (T = C ∨ T = D) ∧ x ≠ y ∧
      x ∈ (vertices g T ∩ U) ∩ vertices g F ∧
      y ∈ (vertices g T ∩ U) ∩ vertices g F ∧
      X ⊆ F ∧ Ends g X x y ∧
      (vertices g X ∩ Z).Nonempty ∧
      (vertices g (F \ X) ∩ Z).Nonempty := by
  classical
  have hSepCD := h.separate hC hD hCD
  have hSepCF := h.separate hC hF hCF
  have hSepDF := h.separate hD hF hDF
  have hfullC (w : V) (hwC : w ∈ vertices g C) (hwF : w ∈ vertices g F) :
      star g w ⊆ C ∪ F := h.full_star hq hl hC hF hCF hwC hwF
  have hfullD (w : V) (hwD : w ∈ vertices g D) (hwF : w ∈ vertices g F) :
      star g w ⊆ D ∪ F := h.full_star hq hl hD hF hDF hwD hwF
  have hBorderZ : border g Z ⊆ F := by
    intro e heZ
    have heEnds : ((g e).1 ∈ Z ∧ (g e).2 ∉ Z) ∨
        ((g e).2 ∈ Z ∧ (g e).1 ∉ Z) := by
      rw [mem_border] at heZ
      by_cases h₁ : (g e).1 ∈ Z
      · by_cases h₂ : (g e).2 ∈ Z
        · exact (heZ (by simp [h₁, h₂])).elim
        · exact .inl ⟨h₁, h₂⟩
      · by_cases h₂ : (g e).2 ∈ Z
        · exact .inr ⟨h₂, h₁⟩
        · exact (heZ (by simp [h₁, h₂])).elim
    rcases heEnds with heEnds | heEnds
    · have hz : (g e).1 ∈ Z := heEnds.1
      have hzU : (g e).1 ∈ U := by rw [hZ] at hz; exact (mem_sdiff.mp hz).1
      have hzOut : (g e).1 ∉ vertices g C ∪ vertices g D := by
        rw [hZ] at hz
        exact (mem_sdiff.mp hz).2
      have heC : e ∉ C := fun heC => hzOut (mem_union_left _ (ends_mem (g := g) heC).1)
      have heD : e ∉ D := fun heD => hzOut (mem_union_right _ (ends_mem (g := g) heD).1)
      by_cases hyU : (g e).2 ∈ U
      · have hyCD : (g e).2 ∈ vertices g C ∪ vertices g D := by
          by_cases hyCD : (g e).2 ∈ vertices g C ∪ vertices g D
          · exact hyCD
          · exfalso
            have : (g e).2 ∈ Z := by rw [hZ]; exact mem_sdiff.mpr ⟨hyU, hyCD⟩
            exact heEnds.2 this
        have hyv : (g e).2 ≠ v := by
          intro hyv
          have hstar : e ∈ star g v := by
            apply (star_iff hl).mpr
            exact .inr hyv
          rcases mem_union.mp (h.full_star hq hl hC hD hCD hvC hvD hstar) with heC' | heD'
          · exact heC heC'
          · exact heD heD'
        have hyF := hcontacts (g e).2 hyU (by simpa using hyCD) hyv
        rcases mem_union.mp hyCD with hyC | hyD
        · rcases mem_union.mp (hfullC (g e).2 hyC hyF
            ((star_iff hl).mpr (.inr rfl))) with heC' | heF
          · exact (heC heC').elim
          · exact heF
        · rcases mem_union.mp (hfullD (g e).2 hyD hyF
            ((star_iff hl).mpr (.inr rfl))) with heD' | heF
          · exact (heD heD').elim
          · exact heF
      · apply hout
        exact mem_sdiff.mpr ⟨(by rw [mem_border]; simp [hzU, hyU]), by simp [heC, heD]⟩
    · have hz : (g e).2 ∈ Z := heEnds.1
      have hzU : (g e).2 ∈ U := by rw [hZ] at hz; exact (mem_sdiff.mp hz).1
      have hzOut : (g e).2 ∉ vertices g C ∪ vertices g D := by
        rw [hZ] at hz
        exact (mem_sdiff.mp hz).2
      have heC : e ∉ C := fun heC => hzOut (mem_union_left _ (ends_mem (g := g) heC).2)
      have heD : e ∉ D := fun heD => hzOut (mem_union_right _ (ends_mem (g := g) heD).2)
      by_cases hxU : (g e).1 ∈ U
      · have hxCD : (g e).1 ∈ vertices g C ∪ vertices g D := by
          by_cases hxCD : (g e).1 ∈ vertices g C ∪ vertices g D
          · exact hxCD
          · exfalso
            have : (g e).1 ∈ Z := by rw [hZ]; exact mem_sdiff.mpr ⟨hxU, hxCD⟩
            exact heEnds.2 this
        have hxv : (g e).1 ≠ v := by
          intro hxv
          have hstar : e ∈ star g v := (star_iff hl).mpr (.inl hxv)
          rcases mem_union.mp (h.full_star hq hl hC hD hCD hvC hvD hstar) with heC' | heD'
          · exact heC heC'
          · exact heD heD'
        have hxF := hcontacts (g e).1 hxU (by simpa using hxCD) hxv
        rcases mem_union.mp hxCD with hxC | hxD
        · rcases mem_union.mp (hfullC (g e).1 hxC hxF
            ((star_iff hl).mpr (.inl rfl))) with heC' | heF
          · exact (heC heC').elim
          · exact heF
        · rcases mem_union.mp (hfullD (g e).1 hxD hxF
            ((star_iff hl).mpr (.inl rfl))) with heD' | heF
          · exact (heD heD').elim
          · exact heF
      · apply hout
        exact mem_sdiff.mpr ⟨(by rw [mem_border]; simp [hzU, hxU]), by simp [heC, heD]⟩
  have hZsubU : Z ⊆ U := by rw [hZ]; exact sdiff_subset
  have hZcard : 2 ≤ Z.card := by
    by_contra hsmall
    have hZone : Z.card = 1 := by
      have := hZne.card_pos
      omega
    obtain ⟨z, rfl⟩ := card_eq_one.mp hZone
    have hBorderStar : border g {z} = star g z := by
      ext e
      simp only [mem_border, mem_singleton, Paired.star, mem_filter, mem_univ, true_and]
      by_cases h₁ : (g e).1 = z <;> by_cases h₂ : (g e).2 = z <;>
        simp [h₁, h₂, hl e]
    have hBcard : (border g {z}).card = 4 := by rw [hBorderStar, hq.degree]
    have hzF : z ∈ vertices g F := by
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (border g {z}).card)
      exact (vertex_iff hl).mpr ⟨e, mem_inter.mpr ⟨hBorderZ he,
        hBorderStar ▸ he⟩⟩
    have hle := card_le_card (inter_subset_inter hBorderZ (Subset.refl (star g z)))
    rw [inter_eq_left.mpr (hBorderStar ▸ Subset.refl (border g {z})),
      hBcard, (h.circuit hF).degree hl hzF] at hle
    omega
  have hZcCard : 2 ≤ Zᶜ.card := by
    have hCV : 2 ≤ (vertices g C).card := two_vertices hl (h.ne hC)
    have hsub : vertices g C ⊆ Zᶜ := by
      intro w hw
      rw [mem_compl]
      intro hwZ
      rw [hZ] at hwZ
      exact (mem_sdiff.mp hwZ).2 (mem_union_left _ hw)
    exact hCV.trans (card_le_card hsub)
  have hcutZ : 6 ≤ (border g Z).card := hSix Z hZcard hZcCard
  let SC := (vertices g C ∩ U) ∩ vertices g F
  let SD := (vertices g D ∩ U) ∩ vertices g F
  let S := SC ∪ SD
  have hSCSD : Disjoint SC SD := by
    apply disjoint_left.mpr
    intro w hwC hwD
    have hwC' := (mem_inter.mp (mem_inter.mp hwC).1).1
    have hwD' := (mem_inter.mp (mem_inter.mp hwD).1).1
    have hwF := (mem_inter.mp hwC).2
    rcases h.only_two hq hl hC hD hF hCD hwC' hwD' hwF with hEq | hEq
    · exact hCF hEq.symm
    · exact hDF hEq.symm
  have hInternalContact : ∀ e ∈ border g Z, e ∉ border g U →
      ∃ w ∈ S, e ∈ star g w := by
    intro e heZ heU
    have heDiff : ¬((g e).1 ∈ Z ↔ (g e).2 ∈ Z) := by
      rwa [mem_border] at heZ
    have heSameU : (g e).1 ∈ U ↔ (g e).2 ∈ U := by
      rw [mem_border] at heU
      exact Classical.not_not.mp heU
    have one_contact (z w : V) (hz : z ∈ Z) (hw : w ∉ Z)
        (hzU : z ∈ U) (hwU : w ∈ U)
        (hze : e ∈ star g z) (hzw : e ∈ star g w) : ∃ q ∈ S, e ∈ star g q := by
      have hzOut : z ∉ vertices g C ∪ vertices g D := by
        rw [hZ] at hz
        exact (mem_sdiff.mp hz).2
      have hwCD : w ∈ vertices g C ∪ vertices g D := by
        by_cases hwCD : w ∈ vertices g C ∪ vertices g D
        · exact hwCD
        · exact (hw (by rw [hZ]; exact mem_sdiff.mpr ⟨hwU, hwCD⟩)).elim
      have hwv : w ≠ v := by
        intro hwv
        have heCD := h.full_star hq hl hC hD hCD hvC hvD (hwv ▸ hzw)
        have heNotC : e ∉ C := fun heC => hzOut (mem_union_left _
          ((vertex_iff hl).mpr ⟨e, mem_inter.mpr ⟨heC, hze⟩⟩))
        have heNotD : e ∉ D := fun heD => hzOut (mem_union_right _
          ((vertex_iff hl).mpr ⟨e, mem_inter.mpr ⟨heD, hze⟩⟩))
        rcases mem_union.mp heCD with heC | heD
        · exact heNotC heC
        · exact heNotD heD
      have hwF := hcontacts w hwU (by simpa using hwCD) hwv
      rcases mem_union.mp hwCD with hwC | hwD
      · exact ⟨w, mem_union_left SD (mem_inter.mpr ⟨mem_inter.mpr ⟨hwC, hwU⟩, hwF⟩), hzw⟩
      · exact ⟨w, mem_union_right SC (mem_inter.mpr ⟨mem_inter.mpr ⟨hwD, hwU⟩, hwF⟩), hzw⟩
    by_cases h₁ : (g e).1 ∈ Z
    · have h₂ : (g e).2 ∉ Z := fun h₂ => heDiff ⟨fun _ => h₂, fun _ => h₁⟩
      exact one_contact (g e).1 (g e).2 h₁ h₂ (hZsubU h₁)
        (heSameU.mp (hZsubU h₁)) ((star_iff hl).mpr (.inl rfl))
        ((star_iff hl).mpr (.inr rfl))
    · have h₂ : (g e).2 ∈ Z := by
        by_cases h₂ : (g e).2 ∈ Z
        · exact h₂
        · exact (heDiff ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩).elim
      exact one_contact (g e).2 (g e).1 h₂ h₁ (hZsubU h₂)
        (heSameU.mpr (hZsubU h₂)) ((star_iff hl).mpr (.inr rfl))
        ((star_iff hl).mpr (.inl rfl))
  by_contra! hnone
  have hMissing
      (T : Finset E) (hT : T = C ∨ T = D) (hTP : T ∈ P)
      (ST : Finset V) (hST : ST = (vertices g T ∩ U) ∩ vertices g F)
      (hSTtwo : ST.card = 2) (x : V) (hx : x ∈ ST) :
      ∃ y : V, ∃ M : Finset E, x ≠ y ∧ y ∈ ST ∧ M ⊆ F ∧
        Ends g M x y ∧ vertices g M ∩ Z = ∅ := by
    have herase : (ST.erase x).card = 1 := by
      rw [card_erase_of_mem hx, hSTtwo]
    obtain ⟨y, hyEq⟩ := card_eq_one.mp herase
    have hyErase : y ∈ ST.erase x := by simp [hyEq]
    have hy : y ∈ ST := (mem_erase.mp hyErase).2
    have hxy : x ≠ y := fun hxy => (mem_erase.mp hyErase).1 hxy.symm
    have hx' : x ∈ (vertices g T ∩ U) ∩ vertices g F := by simpa [hST] using hx
    have hy' : y ∈ (vertices g T ∩ U) ∩ vertices g F := by simpa [hST] using hy
    obtain ⟨X, hXF, eX⟩ := (h.circuit hF).arc
      (mem_inter.mp hx').2 (mem_inter.mp hy').2
    have hfail := hnone T X x y hT hxy hx' hy' hXF eX
    by_cases hXZ : (vertices g X ∩ Z).Nonempty
    · refine ⟨y, F \ X, hxy, hy, sdiff_subset,
        eX.rest hXF (h.circuit hF).even, ?_⟩
      exact not_nonempty_iff_eq_empty.mp (fun h => hfail hXZ h)
    · exact ⟨y, X, hxy, hy, hXF, eX, not_nonempty_iff_eq_empty.mp hXZ⟩
  have hContactBound
      (T : Finset E) (hT : T = C ∨ T = D) (hTP : T ∈ P)
      (ST : Finset V) (hST : ST = (vertices g T ∩ U) ∩ vertices g F)
      (hSTtwo : ST.card = 2) (x : V) (hx : x ∈ ST) :
      (border g Z ∩ star g x).card ≤ 1 := by
    obtain ⟨y, M, hxy, hy, hMF, eM, hMZ⟩ :=
      hMissing T hT hTP ST hST hSTtwo x hx
    have hxF : x ∈ vertices g F := (mem_inter.mp (hST ▸ hx)).2
    have hMstar : (M ∩ star g x).card = 1 :=
      eM.first_degree (h.circuit hF) hl hMF hxy
    have hdis : Disjoint M (border g Z) := by
      apply disjoint_left.mpr
      intro e heM heZ
      rw [mem_border] at heZ
      have heEnds := ends_mem (g := g) heM
      have : (vertices g M ∩ Z).Nonempty := by
        by_cases h₁ : (g e).1 ∈ Z
        · exact ⟨(g e).1, mem_inter.mpr ⟨heEnds.1, h₁⟩⟩
        · have h₂ : (g e).2 ∈ Z := by
            by_cases h₂ : (g e).2 ∈ Z
            · exact h₂
            · exact (heZ ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩).elim
          exact ⟨(g e).2, mem_inter.mpr ⟨heEnds.2, h₂⟩⟩
      exact (not_nonempty_iff_eq_empty.mpr hMZ) this
    have hsub : border g Z ∩ star g x ⊆ (F ∩ star g x) \ M := by
      intro e he
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hBorderZ (mem_inter.mp he).1,
        (mem_inter.mp he).2⟩, fun heM => disjoint_left.mp hdis heM (mem_inter.mp he).1⟩
    have hMint : M ∩ star g x ⊆ F ∩ star g x :=
      inter_subset_inter hMF (Subset.refl _)
    have hcard := card_sdiff_add_card_inter (F ∩ star g x) M
    have hinter : (F ∩ star g x) ∩ M = M ∩ star g x := by
      ext e
      simp only [mem_inter]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h => ⟨⟨hMF h.1, h.2⟩, h.1⟩
    rw [hinter, hMstar, (h.circuit hF).degree hl hxF] at hcard
    exact (card_le_card hsub).trans (by omega)
  have hSbound (x : V) (hx : x ∈ S) :
      (border g Z ∩ star g x).card ≤ 1 := by
    rcases mem_union.mp hx with hxC | hxD
    · have hSCtwo : SC.card = 2 := by
        rcases hpairC with h0 | h2
        · have hz : SC.card = 0 := by simpa [SC] using h0
          exact (by have := card_pos.mpr ⟨x, hxC⟩; omega)
        · simpa [SC] using h2
      exact hContactBound C (.inl rfl) hC SC (by rfl) hSCtwo x hxC
    · have hSDtwo : SD.card = 2 := by
        rcases hpairD with h0 | h2
        · have hz : SD.card = 0 := by simpa [SD] using h0
          exact (by have := card_pos.mpr ⟨x, hxD⟩; omega)
        · simpa [SD] using h2
      exact hContactBound D (.inr rfl) hD SD (by rfl) hSDtwo x hxD
  let L := border g Z ∩ border g U
  have hLsub : L ⊆ border g U \ (C ∪ D) := by
    intro e he
    have heZ := (mem_inter.mp he).1
    have heU := (mem_inter.mp he).2
    have heF := hBorderZ heZ
    have heC : e ∉ C := fun heC => disjoint_left.mp hSepCF heC heF
    have heD : e ∉ D := fun heD => disjoint_left.mp hSepDF heD heF
    exact mem_sdiff.mpr ⟨heU, by simp [heC, heD]⟩
  have hLcard : L.card ≤ 2 := by
    have := card_le_card hLsub
    simpa [houtCard] using this
  have hcover : border g Z ⊆ L ∪ S.biUnion (fun x => border g Z ∩ star g x) := by
    intro e heZ
    by_cases heU : e ∈ border g U
    · exact mem_union_left _ (mem_inter.mpr ⟨heZ, heU⟩)
    · obtain ⟨x, hxS, hex⟩ := hInternalContact e heZ heU
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxS, mem_inter.mpr ⟨heZ, hex⟩⟩)
  have hScard : 4 ≤ S.card := by
    by_contra! hsmall
    have hUnion := card_biUnion_le_card_mul S
      (fun x => border g Z ∩ star g x) 1 hSbound
    have hwhole := card_le_card hcover
    have hu := card_union_le L (S.biUnion (fun x => border g Z ∩ star g x))
    have htotal : (border g Z).card ≤ L.card + S.card := by omega
    omega
  have hSformula : S.card = SC.card + SD.card := by
    change (SC ∪ SD).card = SC.card + SD.card
    exact card_union_of_disjoint hSCSD
  have hSCtwo : SC.card = 2 := by
    rcases hpairC with h0 | h2
    · have hSCzero : SC.card = 0 := by simpa [SC] using h0
      have hSDle : SD.card ≤ 2 := by
        rcases hpairD with hD0 | hD2
        · have : SD.card = 0 := by simpa [SD] using hD0
          omega
        · have : SD.card = 2 := by simpa [SD] using hD2
          omega
      omega
    · simpa [SC] using h2
  have hSDtwo : SD.card = 2 := by
    rcases hpairD with h0 | h2
    · have hSDzero : SD.card = 0 := by simpa [SD] using h0
      omega
    · simpa [SD] using h2
  have hScardEq : S.card = 4 := by
    rw [hSformula, hSCtwo, hSDtwo]
  obtain ⟨x, y, hxy, hSCeq⟩ := card_eq_two.mp hSCtwo
  have hxSC : x ∈ SC := by simp [hSCeq]
  obtain ⟨y', M, hxy', hy'SC, hMF, eM, hMZ⟩ :=
    hMissing C (.inl rfl) hC SC (by rfl) hSCtwo x hxSC
  have hyEq : y' = y := by
    have hyMem : y' ∈ ({x, y} : Finset V) := by simpa [hSCeq] using hy'SC
    rcases mem_insert.mp hyMem with hyx | hyy
    · exact (hxy' hyx.symm).elim
    · exact mem_singleton.mp hyy
  subst y'
  have hCDmeet : (vertices g C ∩ vertices g D).Nonempty :=
    ⟨v, mem_inter.mpr ⟨hvC, hvD⟩⟩
  have hFDtwo : 2 ≤ (vertices g F ∩ vertices g D).card := by
    have hsub : SD ⊆ vertices g F ∩ vertices g D := by
      intro w hw
      exact mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_inter.mp (mem_inter.mp hw).1).1⟩
    exact hSDtwo.ge.trans (card_le_card hsub)
  have hxC : x ∈ vertices g C := (mem_inter.mp (mem_inter.mp hxSC).1).1
  have hyC : y ∈ vertices g C := by
    have : y ∈ SC := by simp [hSCeq]
    exact (mem_inter.mp (mem_inter.mp this).1).1
  have hMD : (vertices g M ∩ vertices g D).Nonempty :=
    h.other_arc_meets hq hl hF hC hD hCF.symm hDF.symm hCD
    hCDmeet hFDtwo hMF eM hxy' hxC hyC
  obtain ⟨q, hqBoth⟩ := hMD
  have ⟨hqM, hqD⟩ := mem_inter.mp hqBoth
  have hqF : q ∈ vertices g F := vertices_mono hMF hqM
  have hSDall : SD = vertices g D ∩ vertices g F := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hw).1).1, (mem_inter.mp hw).2⟩
    · have hb := h.contacts_le_two hl hD hF hDF
      rw [hSDtwo]
      exact hb
  have hqSD : q ∈ SD := by rw [hSDall]; exact mem_inter.mpr ⟨hqD, hqF⟩
  have hqx : q ≠ x := by
    intro hqx
    exact (h.only_two hq hl hD hF hC hDF hqD hqF (hqx ▸ hxC)).elim hCD hCF
  have hqy : q ≠ y := by
    intro hqy
    exact (h.only_two hq hl hD hF hC hDF hqD hqF (hqy ▸ hyC)).elim hCD hCF
  have hMq : (M ∩ star g q).card = 2 :=
    eM.interior_degree (h.circuit hF) hl hMF hqM hqx hqy
  have hqZero : border g Z ∩ star g q = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    have heF : e ∈ F := hBorderZ (mem_inter.mp he).1
    have hFq : (F ∩ star g q).card = 2 := (h.circuit hF).degree hl hqF
    have hMFq : M ∩ star g q = F ∩ star g q := by
      apply eq_of_subset_of_card_le (inter_subset_inter hMF (Subset.refl _))
      omega
    have heM : e ∈ M := by
      have : e ∈ F ∩ star g q := mem_inter.mpr ⟨heF, (mem_inter.mp he).2⟩
      rw [← hMFq] at this
      exact (mem_inter.mp this).1
    have hdis : Disjoint M (border g Z) := by
      apply disjoint_left.mpr
      intro d hdM hdZ
      rw [mem_border] at hdZ
      have hdEnds := ends_mem (g := g) hdM
      have : (vertices g M ∩ Z).Nonempty := by
        by_cases h₁ : (g d).1 ∈ Z
        · exact ⟨(g d).1, mem_inter.mpr ⟨hdEnds.1, h₁⟩⟩
        · have h₂ : (g d).2 ∈ Z := by
            by_cases h₂ : (g d).2 ∈ Z
            · exact h₂
            · exact (hdZ ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩).elim
          exact ⟨(g d).2, mem_inter.mpr ⟨hdEnds.2, h₂⟩⟩
      exact (not_nonempty_iff_eq_empty.mpr hMZ) this
    exact disjoint_left.mp hdis heM (mem_inter.mp he).1
  have hqS : q ∈ S := mem_union_right SC hqSD
  have hUnionErase :
      S.biUnion (fun z => border g Z ∩ star g z) =
        (S.erase q).biUnion (fun z => border g Z ∩ star g z) := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨z, hzS, hez⟩ := mem_biUnion.mp he
      have hzq : z ≠ q := by
        intro heq
        have : e ∈ border g Z ∩ star g q := heq ▸ hez
        rw [hqZero] at this
        exact not_mem_empty e this
      exact mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hzq, hzS⟩, hez⟩
    · intro e he
      obtain ⟨z, hz, hez⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨z, mem_of_mem_erase hz, hez⟩
  have hEraseUnion := card_biUnion_le_card_mul (S.erase q)
    (fun w => border g Z ∩ star g w) 1
    (fun w hw => hSbound w (mem_of_mem_erase hw))
  rw [← hUnionErase, card_erase_of_mem hqS, hScardEq] at hEraseUnion
  have hwhole := card_le_card hcover
  have hu := card_union_le L (S.biUnion (fun w => border g Z ∩ star g w))
  omega

end
end CycleMidpoint
