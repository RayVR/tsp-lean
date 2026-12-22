import CycleMidpoint.Stable
import CycleMidpoint.SelectionConnectivity

namespace CycleMidpoint
open Finset

variable {V : Type} [DecidableEq V]
variable {g : V → V → Prop} {T S : Finset V}

private lemma one_of_three_members
    (hcard : S.card ≤ 2) {z x y : V}
    (hz : z ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    x = z ∨ y = z := by
  by_contra h
  push_neg at h
  have hsub : ({z, x, y} : Finset V) ⊆ S := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hc := card_le_card hsub
  have hthree : ({z, x, y} : Finset V).card = 3 := by
    simp [h.1.symm, h.2.symm, hxy]
  rw [hthree] at hc
  omega

omit [DecidableEq V] in
private lemma externalClique_off_unprotected
    (hsymm : Symmetric g)
    (hretain : ∀ {v}, v ∈ T → v ∉ S → ∀ {w}, g v w → w ∈ T)
    (hext : ExternalClique g T S)
    (D : Finset V) (hD : ∀ d ∈ D, d ∈ T ∧ d ∉ S)
    (f : V → Bool)
    (hedge : ∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y) :
    g x y ∨ f x = f y := by
  apply hext f
  · intro u v huv hout
    have huD : u ∉ D := by
      intro hu
      rcases hD u hu with ⟨huT, huS⟩
      rcases hout with huout | hvout
      · exact huout huT
      · exact hvout (hretain huT huS huv)
    have hvD : v ∉ D := by
      intro hv
      rcases hD v hv with ⟨hvT, hvS⟩
      rcases hout with huout | hvout
      · exact huout (hretain hvT hvS (hsymm huv))
      · exact hvout hvT
    exact hedge u huD v hvD huv
  · exact hxS
  · exact hyS
  · exact hxy

/-- A torso vertex with no protection is stable in the initial graph. -/
theorem stable_of_leaf_torso
    (hsymm : Symmetric g)
    (hirr : Irreflexive g)
    (hST : S ⊆ T)
    (hScard : S.card ≤ 2)
    (hretain : ∀ {v}, v ∈ T → v ∉ S → ∀ {w}, g v w → w ∈ T)
    (hfour : 4 ≤ T.card)
    (hthree : ThreeConnected (leafTorso g T S))
    (hext : ExternalClique g T S)
    {a : V} (haT : a ∈ T) (haS : a ∉ S) : Stable g a := by
  classical
  intro z f hedge x y hax hay hxz hyz
  have hxT : x ∈ T := hretain haT haS hax
  have hyT : y ∈ T := hretain haT haS hay
  let aw : ↑T := ⟨a, haT⟩
  let xw : ↑T := ⟨x, hxT⟩
  let yw : ↑T := ⟨y, hyT⟩
  let F : ↑T → Bool := fun u ↦ f u.1
  by_cases hzT : z ∈ T
  · let zw : ↑T := ⟨z, hzT⟩
    have htorso : ∀ u ∉ ({aw, zw} : Finset ↑T),
        ∀ v ∉ ({aw, zw} : Finset ↑T), leafTorso g T S u v → F u = F v := by
      intro u hu v hv huv
      rcases huv with huv | ⟨huS, hvS, huvne⟩
      · apply hedge u.1 (by
          simp only [mem_insert, mem_singleton, not_or] at hu ⊢
          exact ⟨fun h ↦ hu.1 (Subtype.ext h), fun h ↦ hu.2 (Subtype.ext h)⟩)
          v.1 (by
          simp only [mem_insert, mem_singleton, not_or] at hv ⊢
          exact ⟨fun h ↦ hv.1 (Subtype.ext h), fun h ↦ hv.2 (Subtype.ext h)⟩) huv
      · by_cases hzS : z ∈ S
        · rcases one_of_three_members hScard hzS huS hvS
              (fun h ↦ huvne (Subtype.ext h)) with huz | hvz
          · have huw : u = zw := Subtype.ext huz
            exact (hu (by simp [huw])).elim
          · have hvw : v = zw := Subtype.ext hvz
            exact (hv (by simp [hvw])).elim
        · rcases externalClique_off_unprotected hsymm hretain hext {a, z}
              (by
                intro d hd
                simp only [mem_insert, mem_singleton] at hd
                rcases hd with rfl | rfl
                · exact ⟨haT, haS⟩
                · exact ⟨hzT, hzS⟩)
              f hedge huS hvS (fun h ↦ huvne (Subtype.ext h)) with h | h
          · exact hedge u.1 (by
                simp only [mem_insert, mem_singleton, not_or] at hu ⊢
                exact ⟨fun h' ↦ hu.1 (Subtype.ext h'), fun h' ↦ hu.2 (Subtype.ext h')⟩)
              v.1 (by
                simp only [mem_insert, mem_singleton, not_or] at hv ⊢
                exact ⟨fun h' ↦ hv.1 (Subtype.ext h'), fun h' ↦ hv.2 (Subtype.ext h')⟩) h
          · exact h
    have hall := hthree.labels_away_two aw zw F htorso
    have hxa : x ≠ a := by
      intro h
      subst x
      exact hirr a hax
    have hya : y ≠ a := by
      intro h
      subst y
      exact hirr a hay
    exact hall xw (by simp [aw, zw, xw, hxz, hxa]) yw
      (by simp [aw, zw, yw, hyz, hya])
  · have htorso_original : ∀ u ∉ ({aw} : Finset ↑T),
        ∀ v ∉ ({aw} : Finset ↑T), g u.1 v.1 → F u = F v := by
      intro u hu v hv huv
      apply hedge u.1 (by
        simp only [mem_insert, mem_singleton, not_or] at ⊢
        exact ⟨fun h ↦ hu (mem_singleton.mpr (Subtype.ext h)),
          fun h ↦ hzT (h ▸ u.property)⟩)
        v.1 (by
        simp only [mem_insert, mem_singleton, not_or] at ⊢
        exact ⟨fun h ↦ hv (mem_singleton.mpr (Subtype.ext h)),
          fun h ↦ hzT (h ▸ v.property)⟩) huv
    by_cases hS : S.card = 2
    · obtain ⟨s, t, hst, rfl⟩ := card_eq_two.mp hS
      have hsT : s ∈ T := hST (by simp)
      have htT : t ∈ T := hST (by simp)
      let sw : ↑T := ⟨s, hsT⟩
      let tw : ↑T := ⟨t, htT⟩
      have ha_sw : aw ≠ sw := by
        intro h
        apply haS
        exact mem_insert.mpr (.inl (congrArg Subtype.val h))
      have ha_tw : aw ≠ tw := by
        intro h
        apply haS
        exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Subtype.val h)))
      have hsw_tw : sw ≠ tw := by
        intro h
        exact hst (congrArg Subtype.val h)
      have hedge_except : ∀ u ∉ ({aw} : Finset ↑T),
          ∀ v ∉ ({aw} : Finset ↑T), leafTorso g T {s, t} u v →
          (u = sw ∧ v = tw) ∨ (u = tw ∧ v = sw) ∨ F u = F v := by
        intro u hu v hv huv
        rcases huv with huv | ⟨huS, hvS, huvne⟩
        · exact Or.inr (Or.inr (htorso_original u hu v hv huv))
        · simp only [mem_insert, mem_singleton] at huS hvS
          rcases huS with huS | huS <;> rcases hvS with hvS | hvS
          · exact (huvne (Subtype.ext (huS.trans hvS.symm))).elim
          · exact Or.inl ⟨Subtype.ext huS, Subtype.ext hvS⟩
          · exact Or.inr (Or.inl ⟨Subtype.ext huS, Subtype.ext hvS⟩)
          · exact (huvne (Subtype.ext (huS.trans hvS.symm))).elim
      have hall := ThreeConnected.labels_away_one_except_edge
        (by simpa using hfour) hthree ha_sw ha_tw hsw_tw F hedge_except
      have hxa : x ≠ a := by
        intro h
        subst x
        exact hirr a hax
      have hya : y ≠ a := by
        intro h
        subst y
        exact hirr a hay
      exact hall xw (by simp [aw, xw, hxa]) yw (by simp [aw, yw, hya])
    · have htorso : ∀ u ∉ ({aw} : Finset ↑T),
          ∀ v ∉ ({aw} : Finset ↑T), leafTorso g T S u v → F u = F v := by
        intro u hu v hv huv
        rcases huv with huv | ⟨huS, hvS, huvne⟩
        · exact htorso_original u hu v hv huv
        · have hle : S.card ≤ 1 := by omega
          have heq := (card_le_one_iff.mp hle) huS hvS
          exact (huvne (Subtype.ext heq)).elim
      have hall := hthree {aw} (by simp) F htorso
      have hxa : x ≠ a := by
        intro h
        subst x
        exact hirr a hax
      have hya : y ≠ a := by
        intro h
        subst y
        exact hirr a hay
      exact hall xw (by simp [aw, xw, hxa]) yw (by simp [aw, yw, hya])

private lemma adjacent_other_of_three
    (hirr : Irreflexive g) (hTcard : T.card = 4)
    {a x : V} (haT : a ∈ T) (hxT : x ∈ T) (hxa : x ≠ a)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hap : g a p) (haq : g a q) (har : g a r)
    (hpT : p ∈ T) (hqT : q ∈ T) (hrT : r ∈ T) : g a x := by
  have hapne : a ≠ p := by
    intro h
    subst p
    exact hirr a hap
  have haqne : a ≠ q := by
    intro h
    subst q
    exact hirr a haq
  have harne : a ≠ r := by
    intro h
    subst r
    exact hirr a har
  have hsub : ({a, p, q, r} : Finset V) ⊆ T := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hset : ({a, p, q, r} : Finset V) = T := by
    apply eq_of_subset_of_card_le hsub
    rw [hTcard]
    simp [hapne, haqne, harne, hpq, hpr, hqr]
  have hx : x ∈ ({a, p, q, r} : Finset V) := hset.symm ▸ hxT
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with h | h | h | h
  · exact (hxa h).elim
  · exact h ▸ hap
  · exact h ▸ haq
  · exact h ▸ har

/-- A robust pair with no protected vertex is stable in the initial graph. -/
theorem stablePair_of_leaf_torso
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hST : S ⊆ T) (hScard : S.card ≤ 2)
    (hretain : ∀ {v}, v ∈ T → v ∉ S → ∀ {w}, g v w → w ∈ T)
    (hfour : 4 ≤ T.card)
    (hthree : ThreeConnected (leafTorso g T S))
    (hext : ExternalClique g T S)
    {a b : V} (haT : a ∈ T) (hbT : b ∈ T) (haS : a ∉ S) (hbS : b ∉ S)
    (hab : g a b)
    (hrobust : ∀ z : ↑T,
      ConnectedAway (leafTorso g T S) {⟨a, haT⟩, ⟨b, hbT⟩, z})
    (hna : ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ g a p ∧ g a q ∧ g a r)
    (hnb : ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ g b p ∧ g b q ∧ g b r) :
    StablePair g a b := by
  classical
  intro z f hedge x hx y hy hxadj hyadj hxy
  have hxT : x ∈ T := hxadj.elim (hretain haT haS) (hretain hbT hbS)
  have hyT : y ∈ T := hyadj.elim (hretain haT haS) (hretain hbT hbS)
  let aw : ↑T := ⟨a, haT⟩
  let bw : ↑T := ⟨b, hbT⟩
  let xw : ↑T := ⟨x, hxT⟩
  let yw : ↑T := ⟨y, hyT⟩
  let F : ↑T → Bool := fun u ↦ f u.1
  have hxab : x ≠ a ∧ x ≠ b := by
    constructor
    · intro h
      exact hx (by simp [h])
    · intro h
      exact hx (by simp [h])
  have hyab : y ≠ a ∧ y ≠ b := by
    constructor
    · intro h
      exact hy (by simp [h])
    · intro h
      exact hy (by simp [h])
  by_cases hzT : z ∈ T
  · let zw : ↑T := ⟨z, hzT⟩
    have htorso : ∀ u ∉ ({aw, bw, zw} : Finset ↑T),
        ∀ v ∉ ({aw, bw, zw} : Finset ↑T), leafTorso g T S u v → F u = F v := by
      intro u hu v hv huv
      rcases huv with huv | ⟨huS, hvS, huvne⟩
      · apply hedge u.1 (by
          simp only [mem_insert, mem_singleton, not_or] at hu ⊢
          exact ⟨fun h ↦ hu.1 (Subtype.ext h), fun h ↦ hu.2.1 (Subtype.ext h),
            fun h ↦ hu.2.2 (Subtype.ext h)⟩)
          v.1 (by
          simp only [mem_insert, mem_singleton, not_or] at hv ⊢
          exact ⟨fun h ↦ hv.1 (Subtype.ext h), fun h ↦ hv.2.1 (Subtype.ext h),
            fun h ↦ hv.2.2 (Subtype.ext h)⟩) huv
      · by_cases hzS : z ∈ S
        · rcases one_of_three_members hScard hzS huS hvS
              (fun h ↦ huvne (Subtype.ext h)) with huz | hvz
          · have huw : u = zw := Subtype.ext huz
            exact (hu (by simp [huw])).elim
          · have hvw : v = zw := Subtype.ext hvz
            exact (hv (by simp [hvw])).elim
        · rcases externalClique_off_unprotected hsymm hretain hext {a, b, z}
              (by
                intro d hd
                simp only [mem_insert, mem_singleton] at hd
                rcases hd with rfl | rfl | rfl
                · exact ⟨haT, haS⟩
                · exact ⟨hbT, hbS⟩
                · exact ⟨hzT, hzS⟩)
              f hedge huS hvS (fun h ↦ huvne (Subtype.ext h)) with h | h
          · exact hedge u.1 (by
                simp only [mem_insert, mem_singleton, not_or] at hu ⊢
                exact ⟨fun h' ↦ hu.1 (Subtype.ext h'), fun h' ↦ hu.2.1 (Subtype.ext h'),
                  fun h' ↦ hu.2.2 (Subtype.ext h')⟩)
              v.1 (by
                simp only [mem_insert, mem_singleton, not_or] at hv ⊢
                exact ⟨fun h' ↦ hv.1 (Subtype.ext h'), fun h' ↦ hv.2.1 (Subtype.ext h'),
                  fun h' ↦ hv.2.2 (Subtype.ext h')⟩) h
          · exact h
    have hxz : x ≠ z := by
      intro h
      exact hx (by simp [h])
    have hyz : y ≠ z := by
      intro h
      exact hy (by simp [h])
    have heq := hrobust zw F htorso xw
      (by simp [aw, bw, zw, xw, hxab.1, hxab.2, hxz]) yw
      (by simp [aw, bw, zw, yw, hyab.1, hyab.2, hyz])
    exact (hxy heq).elim
  · have htorso_original : ∀ u ∉ ({aw, bw} : Finset ↑T),
        ∀ v ∉ ({aw, bw} : Finset ↑T), g u.1 v.1 → F u = F v := by
      intro u hu v hv huv
      apply hedge u.1 (by
        simp only [mem_insert, mem_singleton, not_or] at hu ⊢
        exact ⟨fun h ↦ hu.1 (Subtype.ext h), fun h ↦ hu.2 (Subtype.ext h),
          fun h ↦ hzT (h ▸ u.property)⟩)
        v.1 (by
        simp only [mem_insert, mem_singleton, not_or] at hv ⊢
        exact ⟨fun h ↦ hv.1 (Subtype.ext h), fun h ↦ hv.2 (Subtype.ext h),
          fun h ↦ hzT (h ▸ v.property)⟩) huv
    by_cases hS : S.card = 2
    · obtain ⟨s, t, hst, rfl⟩ := card_eq_two.mp hS
      have hsT : s ∈ T := hST (by simp)
      have htT : t ∈ T := hST (by simp)
      let sw : ↑T := ⟨s, hsT⟩
      let tw : ↑T := ⟨t, htT⟩
      have ha_sw : aw ≠ sw := fun h ↦ haS
        (Finset.mem_insert.mpr (.inl (congrArg Subtype.val h)))
      have hb_sw : bw ≠ sw := fun h ↦ hbS
        (Finset.mem_insert.mpr (.inl (congrArg Subtype.val h)))
      have hsw_tw : sw ≠ tw := fun h ↦ hst (congrArg Subtype.val h)
      have hedge_except : ∀ u ∉ ({aw, bw} : Finset ↑T),
          ∀ v ∉ ({aw, bw} : Finset ↑T), leafTorso g T {s, t} u v →
          (u = sw ∧ v = tw) ∨ (u = tw ∧ v = sw) ∨ F u = F v := by
        intro u hu v hv huv
        rcases huv with huv | ⟨huS, hvS, huvne⟩
        · exact .inr (.inr (htorso_original u hu v hv huv))
        · simp only [mem_insert, mem_singleton] at huS hvS
          rcases huS with huS | huS <;> rcases hvS with hvS | hvS
          · exact (huvne (Subtype.ext (huS.trans hvS.symm))).elim
          · exact .inl ⟨Subtype.ext huS, Subtype.ext hvS⟩
          · exact .inr (.inl ⟨Subtype.ext huS, Subtype.ext hvS⟩)
          · exact (huvne (Subtype.ext (huS.trans hvS.symm))).elim
      rcases pair_labels_except_edge_or_order_four (by simpa using hfour) hrobust
          ha_sw hb_sw hsw_tw F hedge_except with hall | ⟨horder, hsurvive⟩
      · exact (hxy (hall xw (by simp [aw, bw, xw, hxab.1, hxab.2])
          yw (by simp [aw, bw, yw, hyab.1, hyab.2]))).elim
      · have hTcard : T.card = 4 := by simpa using horder
        obtain ⟨p, q, r, hpq, hpr, hqr, hap, haq, har⟩ := hna
        obtain ⟨p', q', r', hpq', hpr', hqr', hbp, hbq, hbr⟩ := hnb
        have hpT := hretain haT haS hap
        have hqT := hretain haT haS haq
        have hrT := hretain haT haS har
        have hpT' := hretain hbT hbS hbp
        have hqT' := hretain hbT hbS hbq
        have hrT' := hretain hbT hbS hbr
        have hax : g a x := adjacent_other_of_three hirr hTcard haT hxT hxab.1
          hpq hpr hqr hap haq har hpT hqT hrT
        have hbx : g b x := adjacent_other_of_three hirr hTcard hbT hxT hxab.2
          hpq' hpr' hqr' hbp hbq hbr hpT' hqT' hrT'
        have hay : g a y := adjacent_other_of_three hirr hTcard haT hyT hyab.1
          hpq hpr hqr hap haq har hpT hqT hrT
        have hby : g b y := adjacent_other_of_three hirr hTcard hbT hyT hyab.2
          hpq' hpr' hqr' hbp hbq hbr hpT' hqT' hrT'
        refine ⟨hax, hbx, hay, hby, ?_⟩
        intro u hu
        have huT := hu.elim (hretain haT haS) (hretain hbT hbS)
        have hxyne : x ≠ y := fun h ↦ hxy (congrArg f h)
        have hsub : ({a, b, x, y} : Finset V) ⊆ T := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hset : ({a, b, x, y} : Finset V) = T := by
          apply eq_of_subset_of_card_le hsub
          rw [hTcard]
          have habne : a ≠ b := by
            intro h
            exact hirr a (h ▸ hab)
          have hcardset : ({a, b, x, y} : Finset V).card = 4 := by
            rw [card_insert_of_not_mem (by
              simp [habne, hxab.1.symm, hyab.1.symm])]
            rw [card_insert_of_not_mem (by
              simp [hxab.2.symm, hyab.2.symm])]
            rw [card_insert_of_not_mem (by simp [hxyne])]
            simp
          omega
        have humem : u ∈ ({a, b, x, y} : Finset V) := hset.symm ▸ huT
        simpa only [mem_insert, mem_singleton] using humem
    · have htorso : ∀ u ∉ ({aw, bw} : Finset ↑T),
          ∀ v ∉ ({aw, bw} : Finset ↑T), leafTorso g T S u v → F u = F v := by
        intro u hu v hv huv
        rcases huv with huv | ⟨huS, hvS, huvne⟩
        · exact htorso_original u hu v hv huv
        · have hle : S.card ≤ 1 := by omega
          have heq := (card_le_one_iff.mp hle) huS hvS
          exact (huvne (Subtype.ext heq)).elim
      have htorso' : ∀ u ∉ ({aw, bw, aw} : Finset ↑T),
          ∀ v ∉ ({aw, bw, aw} : Finset ↑T), leafTorso g T S u v → F u = F v := by
        intro u hu v hv huv
        exact htorso u (by
            intro humem
            apply hu
            simp only [mem_insert, mem_singleton] at humem ⊢
            rcases humem with h | h
            · exact .inl h
            · exact .inr (.inl h))
          v (by
            intro hvmem
            apply hv
            simp only [mem_insert, mem_singleton] at hvmem ⊢
            rcases hvmem with h | h
            · exact .inl h
            · exact .inr (.inl h)) huv
      have heq := hrobust aw F htorso' xw
        (by simp [aw, bw, xw, hxab.1, hxab.2]) yw
        (by simp [aw, bw, yw, hyab.1, hyab.2])
      exact (hxy heq).elim

end CycleMidpoint
